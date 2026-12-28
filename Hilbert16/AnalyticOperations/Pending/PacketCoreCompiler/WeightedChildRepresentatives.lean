import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedRawChildTuple
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual smooth representatives of original weighted child jets -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {T : PacketTest F n b Q}

/-- An actual band room and an original child representative give a
smooth ambient weighted factor with every original evaluation jet. -/
theorem exists_weighted_raw_child_jet_room (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hchild : z ∈ E.domain sign (PacketLabel.child j α a)) :
    ∃ (U : Set (ComplexSpace (n + k))) (v : ComplexSpace (n + k) → ℂ),
      IsOpen U ∧ T.input z ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) v U ∧
        ∀ word, complexIndependentJet word v (T.input z) =
          weightedRawChildJet E sign j α a word z := by
  obtain ⟨room, hxroom, htag, _, _⟩ := exists_band_room E sign j hz
  obtain ⟨W, r, _, hzW, hrtag, hlocal⟩ :=
    (E.raw sign (PacketLabel.child j α a)).locally_represented z hchild
  let raw := C.raw sign (PacketLabel.child j α a)
  have hxr : T.input z ∈ raw.domain r := (hlocal z ⟨hzW, hchild⟩).1
  let U := room.domain ∩ raw.domain r
  have hU : IsOpen U := room.domain_open.inter (raw.domain_open r)
  have hxU : T.input z ∈ U := ⟨hxroom, hxr⟩
  let weight := fun y => Complex.exp (-(a : ℂ) * room.scaleValue j y)
  have hweight : ContDiffOn ℝ (⊤ : ℕ∞) weight U :=
    ((contDiffOn_const.mul (room.scale_smooth j)).cexp).mono inter_subset_left
  have hraw : ContDiffOn ℝ (⊤ : ℕ∞) (raw.value r) U :=
    (raw.smooth r).mono inter_subset_right
  let sample : RepresentativeAt raw (E.raw sign (PacketLabel.child j α a)).lift
      (T.input z) := ⟨r, hxr, hrtag⟩
  have hjetraw : ∀ word, complexIndependentJet word (raw.value r) (T.input z) =
      (E.raw sign (PacketLabel.child j α a)).jet word z :=
    fun word => (evaluation_jet_at_representative
      (E.raw sign (PacketLabel.child j α a)) hchild sample word).symm
  have hjetweight : ∀ word, complexIndependentJet word weight (T.input z) =
      transitionWeightJet E sign j a word z :=
    fun word => transitionWeightJet_eq_complexIndependentJet E sign j a word hz
      room hxroom htag
  refine ⟨U, fun y => weight y * raw.value r y, hU, hxU, hweight.mul hraw, ?_⟩
  intro word
  rw [complexIndependentJet_mul_all_explicit word weight (raw.value r) U hU
    (smooth_jets_differentiable _ _ hU hweight)
    (smooth_jets_differentiable _ _ hU hraw) (T.input z) hxU]
  change ((wordSplits word).map _).sum = ((wordSplits word).map _).sum
  apply list_sum_congr
  intro uv _
  rw [hjetweight, hjetraw]

/-- The finite actual input children share one open ambient restriction
with a supplied outer room. No child determination or independent jet changes. -/
theorem exists_common_weighted_raw_child_jet_room {s : ℕ} (A : PacketTuple C s)
    (E : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool) (j : Fin m)
    (children : Fin s → Finset ℝ) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hchild : ∀ i a, a ∈ children i → z ∈ (E i).domain sign (PacketLabel.child j 0 a))
    {S : Set (ComplexSpace (n + k))} (hS : IsOpen S) (hxS : T.input z ∈ S) :
    ∃ (U : Set (ComplexSpace (n + k)))
      (V : Fin s → ℝ → ComplexSpace (n + k) → ℂ),
      IsOpen U ∧ T.input z ∈ U ∧ U ⊆ S ∧
      (∀ i a, ContDiffOn ℝ (⊤ : ℕ∞) (V i a) U) ∧
      ∀ i a, a ∈ children i → ∀ word,
        complexIndependentJet word (V i a) (T.input z) =
          weightedRawChildJet (E i) sign j 0 a word z := by
  classical
  choose W v hW hxW hv hjet using fun i (a : ↥(children i)) =>
    exists_weighted_raw_child_jet_room (E i) sign j 0 a.val hz (hchild i a.val a.property)
  let U := S ∩ ⋂ i, ⋂ a, W i a
  have hU : IsOpen U := hS.inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite (hW i))
  have hxU : T.input z ∈ U := ⟨hxS, mem_iInter.mpr fun i => mem_iInter.mpr (hxW i)⟩
  let V : Fin s → ℝ → ComplexSpace (n + k) → ℂ :=
    fun i a => if ha : a ∈ children i then v i ⟨a, ha⟩ else fun _ => 0
  refine ⟨U, V, hU, hxU, inter_subset_left, ?_, ?_⟩
  · intro i a
    by_cases ha : a ∈ children i
    · simp only [V, dif_pos ha]
      exact (hv i ⟨a, ha⟩).mono (fun y hy => mem_iInter.mp (mem_iInter.mp hy.2 i) _)
    · simp only [V, dif_neg ha]
      exact contDiffOn_const
  · intro i a ha word
    simpa only [V, dif_pos ha] using hjet i ⟨a, ha⟩ word

end Hilbert16.AnalyticOperations
