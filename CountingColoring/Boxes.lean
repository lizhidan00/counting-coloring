module

/-! Natural-number certificate for the scalar bound of Section 6. -/
@[expose] public section
namespace CountingColoring.Boxes

def N : Nat := 65536

def ep (j : Nat) : Nat :=
  840*N^4 + 480*j*N^3 + 120*j^2*N^2 + 16*j^3*N + j^4
def eqn (j : Nat) : Nat :=
  840*N^3 + 60*j^2*N - (360*j*N^2 + 4*j^3)

def fw (w : Nat) : Nat :=
  (N + w) * (420*N^3 + 510*w*N^2 + 140*w^2*N + 3*w^3)
def fd (w : Nat) : Nat :=
  420*N^3 + 720*w*N^2 + 360*w^2*N + 48*w^3

def arg (a Y Z : Nat) : Nat :=
  let w := 25*a*Y*Z / (11*N*N) + 1
  25*a*fw w / ((11*N+25*a) * fd w) + 1
def lower (a g : Nat) : Nat :=
  (11*N + 25*a) * eqn g * N / (25*ep g)

def newton (r x : Nat) := (x + r/x) / 2
def root (r : Nat) : Nat :=
  let f := newton r
  f (f (f (f (f N)))) + 2

def rad (y P z : Nat) := P^2 - y*(2*z-N)
def exArg (A r : Nat) := 25*A*root r / (11*N) + 1
def total (A P : Nat) := 25*A*P / (11*N) + 1
def tail (x : Nat) := ep x / eqn x + 1 - (N+x)

def bnum (a A y p z Z : Nat) :=
  80000*(3*N-p)*N^3 - (40000*a*y*(3*N-Z)*N + 33*y*(2*N-A)*(100*z-77*N)^2)
def lnum (e : Nat) :=
  120000*e^2 - (17600*N*e + 33*(44*N-77*e)^2)

def compare (A b e t m : Nat) : Bool :=
  let v := t*(t+3*m)
  let d := v+N*(t+2*m)
  decide (1000*4*A*N*v*b*(120000*e*N) ≤ 999*(N+A)^2*d*(240000*N^4)*lnum e)

def accept (a A y Y p P z Z : Nat) : Bool :=
  let g := arg a Y Z
  let e := lower a g
  let r := rad y P z
  let x := exArg A r
  decide (g ≤ 3*N ∧ x ≤ 3*N ∧ r ≤ root r ^ 2 ∧ 40*N ≤ 100*e) &&
    compare A (bnum a A y p z Z) e (total A P) (tail x)

def axis (a A y Y p P z Z : Nat) : Nat :=
  let da := (A-a)*4*N
  let dy := (Y-y)*3*A
  let dp := (P-p)*4*N
  let dz := (Z-z)*6*A*Y/N
  if da ≥ dy && da ≥ dp && da ≥ dz then 0
  else if dy ≥ dp && dy ≥ dz then 1
  else if dp ≥ dz then 2 else 3

def tree : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _,_,_,_,_,_,_,_ => false
  | d+1, a,A,y,Y,p,P,z,Z =>
    if y*z > P*N || p*N + y*(N-Z) > N*N then true
    else if accept a A y Y p P z Z then true
    else match axis a A y Y p P z Z with
      | 0 => let k := (a+A)/2
             tree d a k y Y p P z Z && tree d k A y Y p P z Z
      | 1 => let k := (y+Y)/2
             tree d a A y k p P z Z && tree d a A k Y p P z Z
      | 2 => let k := (p+P)/2
             tree d a A y Y p k z Z && tree d a A y Y k P z Z
      | _ => let k := (z+Z)/2
             tree d a A y Y p P z k && tree d a A y Y p P k Z

end CountingColoring.Boxes
