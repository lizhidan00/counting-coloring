module

public import CountingColoring.Boxes

/-! Small proofs of coverage can be joined without asking the kernel to
normalize the entire subdivision tree in a single reduction. -/
@[expose] public section
namespace CountingColoring.Boxes

inductive Cover : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | leaf {a A y Y p P z Z} (h : tree 44 a A y Y p P z Z = true) : Cover a A y Y p P z Z
  | sa {a A y Y p P z Z} : Cover a ((a+A)/2) y Y p P z Z →
      Cover ((a+A)/2) A y Y p P z Z → Cover a A y Y p P z Z
  | sy {a A y Y p P z Z} : Cover a A y ((y+Y)/2) p P z Z →
      Cover a A ((y+Y)/2) Y p P z Z → Cover a A y Y p P z Z
  | sp {a A y Y p P z Z} : Cover a A y Y p ((p+P)/2) z Z →
      Cover a A y Y ((p+P)/2) P z Z → Cover a A y Y p P z Z
  | sz {a A y Y p P z Z} : Cover a A y Y p P z ((z+Z)/2) →
      Cover a A y Y p P ((z+Z)/2) Z → Cover a A y Y p P z Z

end CountingColoring.Boxes
