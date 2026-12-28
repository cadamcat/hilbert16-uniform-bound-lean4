import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.ExactZeroPrefix
import Hilbert16.CleanRoom.Calculus.FringeInner
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveDerivTransfer
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelValues
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The value and germ reads of word packets on their prepared tests

An evaluation of a word packet may carry its own prepared request. At the same inputs and lifts, the
band logarithms agree and the estimates in its rooms transfer to the word germs on the original tests.
Source: `04-calculus.tex:95–127,245–313,356–402,513–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Prepared tests with the same rooms, paths and working anchors admit the original points if their
backstep is at least the original backstep. -/
theorem _root_.Hilbert16.CleanRoom.JointGrowth.SameTests.admittedRegion_subset
    {O : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b O}
    (same : JointGrowth.SameTests U T) (backstep : R.backstep ≤ O.backstep)
    (H : RateThreshold m) (sign : Bool) (p : Fin m) (region : PacketRegion) :
    T.admittedRegion H sign p region ⊆ U.admittedRegion H sign p region := by
  apply PacketTest.admittedRegion_mono
  · intro z hz
    cases region <;> simpa only [PacketTest.ownerRegion, same.2.2.2.2 sign p] using hz
  · rw [same.2.1]
    linarith
  · rw [same.1]
    exact fun _ h => h

/-- At the same input and lift, keeping the band logarithms keeps the inner-fringe condition. -/
theorem innerVerticalAt_of_word_test {O : PacketRequest m n k b} {C' : PacketCore Tag F n b}
    {T : PacketTest F n b R} {U : PacketTest F n b O} (same : JointGrowth.SameTests U T)
    (E : PacketEvaluation C T) (E' : PacketEvaluation C' U) (lifts : E'.lift = E.lift)
    (logarithms : C'.logarithm = C.logarithm) {θ A₁ K₁ : ℝ} {sign : Bool} {p : Fin m} {z : ℂ}
    (room : z ∈ (T.geometry.room sign p).domain) (inner : InnerVerticalAt T θ A₁ K₁ sign p z) :
    InnerVerticalAt U θ A₁ K₁ sign p z := by
  have room' : z ∈ (U.geometry.room sign p).domain := by
    rwa [same.2.2.2.2 sign p]
  have input : U.input z = T.input z := by
    simp only [PacketTest.input, same.1, same.2.2.1]
  have logs := logarithm_eq_of_same_input_of_logarithm logarithms E E' sign p
    (by rw [lifts]) input.symm room room'
  refine ⟨?_, ?_⟩
  · rw [← logs p, same.1]
    exact inner.1
  · rw [barrier_eq_of_logarithm_eq (fun l => (logs l).symm)]
    exact inner.2

/-- Representatives at the read zero and first-negative labels, and decay of
the values at the first-negative labels of every retained derivative word. -/
def WordValuesAlong {hm : 0 < m} (Dc : DerivativeChain C hm)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (d : ℕ) (sign : Bool) (j : Fin m) (hp : j.val + 1 < m) (rate : ℝ) (i : ℕ → ι) (z : ℕ → ℂ) : Prop :=
  (∀ w slot (α : Space (j.val + 1)), w.length < d → (α = 0 ∨ FirstNegative α) →
    Dc.ReadLabel d α → reachableRawPrefix (Dc.packet w).tree sign (Nat.succ_le_of_lt j.isLt) α →
    ∀ᶠ q in Filter.atTop, Nonempty (RepresentativeAt
      ((Dc.packet (slot :: w)).raw sign ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩)
        ((E (i q)).lift sign ⟨j.val + 1, hp⟩) ((A.test (i q)).input (z q)))) ∧
  ∀ w (α : Space (j.val + 1)), w.length ≤ d → reachableRawPrefix (Dc.packet w).tree sign (Nat.succ_le_of_lt j.isLt) α →
    FirstNegative α → Dc.ReadLabel d α →
    DecayAt rate (fun q => germJet ((Dc.packet w).raw sign ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩)
      ((E (i q)).lift sign ⟨j.val + 1, hp⟩) ((A.test (i q)).input (z q)) [])
      (fun q => (A.test (i q)).path.joinCost j (z q).re)

/-- The selected word evaluations supply the representatives and the values
on the admitted inner fringe of the original tests. -/
theorem wordValuesAlong_of_prepared_words_from {hm : 0 < m} (Dc : DerivativeChain C hm)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (d : ℕ) (sign : Bool) (j : Fin m) (hp : j.val + 1 < m)
    {Aexp θ A₁ K₁ D₀ : ℝ}
    (W : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ d} → PacketRequest m n k b)
    (Aw : ∀ w, ControlledPacketTests F b (W w) ι)
    (Ew : ∀ w i, PacketEvaluation (Dc.packet w.val) ((Aw w).test i))
    (same : ∀ w i, JointGrowth.SameTests ((Aw w).test i) (A.test i))
    (lifts : ∀ w i, (Ew w i).lift = (E i).lift)
    (backstep : ∀ w, R.backstep ≤ (W w).backstep)
    (cut : ι → ℝ)
    (covers : ∀ w (α : Space (j.val + 1)),
      (α = 0 ∨ FirstNegative α) → Dc.ReadLabel d α →
      reachableRawPrefix (Dc.packet w.val).tree sign (Nat.succ_le_of_lt j.isLt) α →
      ∀ i, (A.test i).admittedRegion B.threshold sign j .fringe ⊆
        (Ew w i).domain sign ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩)
    (leaves : ∀ w (α : Space (j.val + 1)),
      reachableRawPrefix (Dc.packet w.val).tree sign (Nat.succ_le_of_lt j.isLt) α →
      FirstNegative α → Dc.ReadLabel d α →
      ∃ (K₀ : ℝ) (q₀ : ℕ), LabelValueDecayInnerPastPowerFrom (Aw w) (Ew w) sign j
        ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩ θ A₁ K₁ Aexp K₀ (leafThreshold B.threshold q₀) cut D₀)
    (i : ℕ → ι) (z : ℕ → ℂ)
    (hz : ∀ q, z q ∈ (A.test (i q)).admittedRegion (leafThreshold B.threshold q) sign j .fringe ∧
      cut (i q) + D₀ ≤ (z q).re ∧
      InnerVerticalAt (A.test (i q)) θ A₁ K₁ sign j (z q)) :
    WordValuesAlong Dc A E d sign j hp Aexp i z := by
  have hzB : ∀ q, z q ∈ (A.test (i q)).admittedRegion B.threshold sign j .fringe := fun q =>
    ⟨(hz q).1.1, (hz q).1.2.1, fun e he => (hz q).1.2.2 e (List.mem_append_left _ he)⟩
  have hlift (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ d}) (q : ℕ) (α : Space (j.val + 1)) :
      ((Ew w (i q)).raw sign ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩).lift =
        (E (i q)).lift sign ⟨j.val + 1, hp⟩ := by
    have read := (Ew w (i q)).raw_lift sign ⟨j.val + 1, hp⟩ α
    rwa [lifts w (i q)] at read
  have hinput (w : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ d}) (q : ℕ) :
      ((Aw w).test (i q)).input (z q) = (A.test (i q)).input (z q) := by
    simp only [PacketTest.input, (same w (i q)).1, (same w (i q)).2.2.1]
  refine ⟨?_, ?_⟩
  · intro w slot α hw hα hread hreach
    refine Filter.Eventually.of_forall fun q => ?_
    have nextReachable : reachableRawPrefix (Dc.packet (slot :: w)).tree sign (Nat.succ_le_of_lt j.isLt) α :=
      reachableRawPrefix_mono hreach fun l π c hc => Dc.children_step w slot sign l π c hc
    let next : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ d} :=
      ⟨slot :: w, by simp only [List.length_cons]; omega⟩
    have hdom := covers next α hα hread nextReachable (i q) (hzB q)
    have rep := evaluation_rep ((Ew next (i q)).raw sign _) hdom
    rwa [hlift, hinput] at rep
  · intro w α hw hreach hneg hread
    let word : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ d} := ⟨w, hw⟩
    obtain ⟨K₀, q₀, leaf⟩ := leaves word α hreach hneg hread
    refine ⟨K₀, ?_⟩
    filter_upwards [eventually_ge_atTop q₀] with q hq
    have hreg : z q ∈ (A.test (i q)).admittedRegion (leafThreshold B.threshold q₀) sign j .fringe :=
      ⟨(hz q).1.1, (hz q).1.2.1, leafThreshold_ready_mono hq (hz q).1.2.2⟩
    have hreg' := (same word (i q)).admittedRegion_subset (backstep word) _ _ _ _ hreg
    have hroom := (A.test (i q)).admittedRegion_subset_domain _ _ _ _ (hzB q)
    have inner := innerVerticalAt_of_word_test (same word (i q)) (E (i q)) (Ew word (i q))
      (lifts word (i q)) (Dc.logarithm w) hroom (hz q).2.2
    have hdom := covers word α (Or.inr hneg) hread hreach (i q) (hzB q)
    have value := leaf (i q) (z q) hreg' (hz q).2.1 inner
    rwa [evaluation_jet_eq_germJet _ hdom [], hlift, hinput, (same word (i q)).1] at value

#print axioms wordValuesAlong_of_prepared_words_from

/-- The word tests are read from their original cut. -/
theorem wordValuesAlong_of_prepared_words {hm : 0 < m} (Dc : DerivativeChain C hm)
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (d : ℕ) (sign : Bool) (j : Fin m) (hp : j.val + 1 < m)
    {Aexp θ A₁ K₁ D₀ : ℝ}
    (W : {w : List (ComplexDerivativeSlot (n + k)) // w.length ≤ d} → PacketRequest m n k b)
    (Aw : ∀ w, ControlledPacketTests F b (W w) ι)
    (Ew : ∀ w i, PacketEvaluation (Dc.packet w.val) ((Aw w).test i))
    (same : ∀ w i, JointGrowth.SameTests ((Aw w).test i) (A.test i))
    (lifts : ∀ w i, (Ew w i).lift = (E i).lift)
    (backstep : ∀ w, R.backstep ≤ (W w).backstep)
    (covers : ∀ w (α : Space (j.val + 1)),
      (α = 0 ∨ FirstNegative α) → Dc.ReadLabel d α →
      reachableRawPrefix (Dc.packet w.val).tree sign (Nat.succ_le_of_lt j.isLt) α →
      ∀ i, (A.test i).admittedRegion B.threshold sign j .fringe ⊆
        (Ew w i).domain sign ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩)
    (leaves : ∀ w (α : Space (j.val + 1)),
      reachableRawPrefix (Dc.packet w.val).tree sign (Nat.succ_le_of_lt j.isLt) α →
      FirstNegative α → Dc.ReadLabel d α →
      ∃ (K₀ : ℝ) (q₀ : ℕ), LabelValueDecayInnerPastPower (Aw w) (Ew w) sign j
        ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, α⟩ θ A₁ K₁ Aexp K₀ (leafThreshold B.threshold q₀) D₀)
    (i : ℕ → ι) (z : ℕ → ℂ)
    (hz : ∀ q, z q ∈ (A.test (i q)).admittedRegion (leafThreshold B.threshold q) sign j .fringe ∧
      (A.test (i q)).workingAnchor - R.backstep + D₀ ≤ (z q).re ∧
      InnerVerticalAt (A.test (i q)) θ A₁ K₁ sign j (z q)) :
    WordValuesAlong Dc A E d sign j hp Aexp i z := by
  refine wordValuesAlong_of_prepared_words_from Dc A E B d sign j hp W Aw Ew same lifts backstep
    (fun i => (A.test i).workingAnchor - R.backstep) covers ?_ i z hz
  intro w α reach negative read
  obtain ⟨K₀, q₀, leaf⟩ := leaves w α reach negative read
  refine ⟨K₀, q₀, fun i z here past inner => leaf i z here ?_ inner⟩
  change ((Aw w).test i).workingAnchor - (W w).backstep + D₀ ≤ z.re
  rw [(same w i).2.1]
  linarith [backstep w]

#print axioms wordValuesAlong_of_prepared_words

end Hilbert16.CleanRoom.Cleanup
