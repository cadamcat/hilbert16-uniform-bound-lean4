import Hilbert16.Blueprint.FlagGeometry
/-! # Global continuation rules of the selected free path -/

noncomputable section

namespace Hilbert16.Blueprint

/-- The actual first nonzero child in a triangular relation. -/
def LeadingChild {m k : ℕ} (F : FlagSignature m k) (i j : Fin m) : Prop :=
  i ∉ Set.range F.freeNode ∧ i < j ∧ 0 < F.coefficient i j ∧
    ∀ l, l < j → F.coefficient i l = 0

/-- A cap is needed precisely above the free leading child of the last
 dependent node in the same height block. Source: 02-flags.tex:305–320. -/
def CapOwner {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (i : Fin m) (d : Fin m) (child : Fin k) : Prop :=
  SameHeight A d i ∧ LeadingChild F d (F.freeNode child) ∧
    i < F.freeNode child ∧
    ∀ e, SameHeight A d e → e ∉ Set.range F.freeNode → e ≤ d

/-- The explicit free-node formulas as identities at every complex argument.
The same entire cap is used as in FreeNodeRule; only the domain restriction
on the four identities is removed. No analyticity of a reciprocal is asserted.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:959–980. -/
def GlobalFreeNodeRule {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (q : ℕ) (P : FreePath F) (B : ℝ) (tuning : Fin k → ℝ) (l : Fin k) : Prop :=
  ((F.freeNode l).val + 1 = m ∧
    ∀ z : ℂ, P.freeLog z l = Complex.exp z ∧
      P.uncappedAnchor (F.freeNode l) = none) ∨
  (∃ next : Fin k, (F.freeNode next).val = (F.freeNode l).val + 1 ∧
    let gap := Real.log (A.scale q (F.freeNode l)) -
      Real.log (A.scale q (F.freeNode next))
    ((¬ ∃ d child, CapOwner A (F.freeNode l) d child) ∧ 0 < gap ∧
      P.uncappedAnchor (F.freeNode l) = some gap ∧
      ∀ z : ℂ, P.freeLog z l = P.freeLog z next +
        (gap : ℂ) * Complex.exp (z - (P.anchor : ℂ))) ∨
    (∃ d child, CapOwner A (F.freeNode l) d child ∧
      0 < tuning l ∧ gap < tuning l * A.scale q (F.freeNode child) ∧
      Real.rpow (P.scale (F.freeNode child) (P.anchor - B)) (-(1 / 4 : ℝ)) ≤ tuning l ∧
      P.uncappedAnchor (F.freeNode l) = none ∧
      let y₀ := tuning l * A.scale q (F.freeNode child)
      let x₀ := y₀ * Real.log (y₀ / (y₀ - gap))
      0 < gap ∧ 0 < x₀ ∧ ∀ z : ℂ,
        let x := (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))
        let y := (tuning l : ℂ) * Complex.exp (P.freeLog z child)
        P.freeLog z l = P.freeLog z next + y * (1 - Complex.exp (-(x / y))))) ∨
  (∃ (length : ℕ) (chain : Fin (length + 1) → Fin m) (terminal : Fin k),
    0 < length ∧ (chain 0).val = (F.freeNode l).val + 1 ∧
    chain (Fin.last length) = F.freeNode terminal ∧
    (∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) ∧
    let tower₀ := (Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)
    let x₀ := Real.log (A.scale q (F.freeNode l)) - tower₀ ^ 2
    0 < x₀ ∧ P.uncappedAnchor (F.freeNode l) = some x₀ ∧
    ∀ z : ℂ,
      P.freeLog z l =
        ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
          (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ)))

/-- One coherent set of anchor data and tunings supplies all free nodes.
This property depends only on the global free logarithms, real logarithms,
uncapped anchors and anchor parameter, which continuing packet paths retain.
Source: 02-flags.tex:288–336,389–392; 03-separation.tex:106–112,959–980. -/
def FollowsFreeRules {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) : Prop :=
  ∃ (A : FlagSequence F) (q : ℕ) (B : ℝ) (tuning : Fin k → ℝ),
    ∀ l : Fin k, GlobalFreeNodeRule A q P B tuning l

end Hilbert16.Blueprint
