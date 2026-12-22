module

public import CountingColoring.CavityMoments

/-! The actual number of colors available at a surviving vertex. -/

@[expose] public section
noncomputable section
namespace CountingColoring.Cavity
open Finset Transport Moments
variable {n q D : ℕ}

def available (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q) (c : Fin q)
    (U B : Sites n) (i : Fin n) (x : Coloring n q) : ℝ :=
  ((restricted L c U B i) \ ((G.neighborFinset i ∩ U).image x)).card

def meanK (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q) (c : Fin q)
    (U B : Sites n) (i : Fin n) :=
  avg (Color.states G L c U B) (available G L c U B i)

def cov (s : Finset (Coloring n q)) (f g : Coloring n q → ℝ) :=
  avg s (fun x => f x * g x) - avg s f * avg s g

def shiftProfile (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Lists n q) (c : Fin q)
    (g : Coloring n q → ℝ) (U B : Sites n) (i : Fin n) :=
  cov (Color.states G L c U B) g (available G L c U B i) / meanK G L c U B i

end CountingColoring.Cavity
