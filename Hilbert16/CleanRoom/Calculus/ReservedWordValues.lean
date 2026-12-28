import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.ExactZeroPrefix
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.RecedingWindowLabelSet
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.Calculus.ZeroLeafPreparedWordTests
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordLabelRequest
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The common family level for the prepared word values -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

set_option maxHeartbeats 4500000 in
/-- On one family the prepared word evaluations and their finitely many
read first-negative labels share one level. The same inner part pays
for the representative and value reads on the original tests.
Source: `03-separation.tex:91–112,1236–1287`; `04-calculus.tex:46–77,504–557`. -/
theorem wordValuesAlong_of_reserved_words_from {hm : 0 < m} (Dc : DerivativeChain C hm)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (d : ℕ) (sign : Bool) (j : Fin m) (hp : j.val + 1 < m)
    (W : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ d} → PacketRequest m n k b)
    (Aw : ∀ w, ControlledPacketTests F b (W w) ι)
    (Ew : ∀ w i, PacketEvaluation (Dc.packet w.val) ((Aw w).test i))
    (same : ∀ w i, JointGrowth.SameTests ((Aw w).test i) (A.test i))
    (lifts : ∀ w i, (Ew w i).lift = (E i).lift)
    (backstep : ∀ w, R.backstep ≤ (W w).backstep) (cut : ι → ℝ)
    (covers : ∀ w (α : Space (j.val + 1)),
      (α = 0 ∨ FirstNegative α) → Dc.ReadLabel d α →
      reachableRawPrefix (Dc.packet w.val).tree sign (Nat.succ_le_of_lt j.isLt) α →
      ∀ i, (A.test i).admittedRegion B.threshold sign j .fringe ⊆
        (Ew w i).domain sign ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩)
    (leaves : ∀ w (α : Space (j.val + 1)),
      reachableRawPrefix (Dc.packet w.val).tree sign (Nat.succ_le_of_lt j.isLt) α →
      FirstNegative α → Dc.ReadLabel d α →
      ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom (Aw w) (Ew w) sign j
        ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩
        (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) 2 (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1)
        (leafThreshold B.threshold q) cut (q : ℝ)) :
    ∃ Q : ℕ, ∀ (i : ℕ → ι) (z : ℕ → ℂ),
      (∀ q, z q ∈ (A.test (i q)).admittedRegion (leafThreshold B.threshold q) sign j .fringe ∧
        cut (i q) + (Q : ℝ) ≤ (z q).re ∧
        InnerVerticalAt (A.test (i q)) (1 / ((Q : ℝ) + 1)) ((Q : ℝ) + 1) 2 sign j (z q)) →
      WordValuesAlong Dc A E d sign j hp (1 / ((Q : ℝ) + 1)) i z := by
  classical
  let Word := {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ d}
  letI : Finite Word := (List.finite_length_le (ComplexDerivativeSlot (n + k)) d).to_subtype
  let Raw (w : Word) := {α : Space (j.val + 1) //
    reachableRawPrefix (Dc.packet w.val).tree sign (Nat.succ_le_of_lt j.isLt) α ∧
      FirstNegative α ∧ Dc.ReadLabel d α}
  letI : ∀ w : Word, Finite (Raw w) := by
    intro w
    let L := (wordLabelRequest Dc d w.val).labels
    let slot (a : Raw w) : {x // x ∈ L} :=
      ⟨(sign, ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, a.val⟩),
        mem_wordLabelRequest Dc (le_refl d) w.val sign ⟨j.val + 1, hp⟩ a.val a.property.1 a.property.2.2⟩
    refine Finite.of_injective slot fun a b eq => ?_
    have he := congrArg Subtype.val eq
    exact Subtype.ext (eq_of_heq ((Sigma.mk.inj_iff.mp (congrArg Prod.snd he)).2))
  let Key := Σ w : Word, Raw w
  have each (a : Key) := leaves a.1 a.2.val a.2.property.1 a.2.property.2.1 a.2.property.2.2
  choose q estimate using each
  obtain ⟨Q, larger⟩ := exists_ge_on (Set.finite_univ (α := Key)) q
  refine ⟨Q, fun i z tested => wordValuesAlong_of_prepared_words_from Dc A E B d sign j hp W Aw Ew
    same lifts backstep cut covers ?_ i z tested⟩
  intro w α reach negative read
  let a : Key := ⟨w, ⟨α, reach, negative, read⟩⟩
  exact ⟨(Q : ℝ) + 1, Q, LabelValueDecayInnerPastPowerFrom.raise_level (larger a (mem_univ _)) (estimate a)⟩

#print axioms wordValuesAlong_of_reserved_words_from

end Hilbert16.CleanRoom.Cleanup
