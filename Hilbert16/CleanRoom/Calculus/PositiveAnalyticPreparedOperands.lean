import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.AnalyticProduct
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRecut
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.LocalElimination
open Hilbert16.AnalyticOperations Hilbert16.CleanRoom.PositiveAnalytic
open scoped Topology

variable {Tag : Type} {m n k s d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The operands selected along the anchor tail are positive and
admit a common cofinal product for the analytic map. Their limiting
tuple is read from the zero coefficients at the selected slots.
Source: `04-calculus.tex:197–241,557–615,623–652`. -/
theorem analytic_commonProduct_of_occurrences_on_tail {t : ℕ}
    (fields : Fin (t + 1) → RealPacketField Tag F n b) (current : PacketRegimeWitness (fields 0).core)
    {skipped : ℕ} (anchors : ∀ a, current.point a = B.point (a + skipped))
    (members : Fin (t + 1) → FrameAtom (fields 0).core)
    (same : ∀ i, (members i).core = (fields i).core)
    (laws : ∀ i, ComplexDatumLaw (fields i).core)
    (sameRoom : ∀ i, (fields i).core.realDomain = (fields 0).core.realDomain)
    {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (atSlot : Fin s → Fin (t + 1))
    (hv : ∀ i, EqOn (fields (atSlot i)).value (value Y (args i)) (fields (atSlot i)).core.realDomain) :
    (∀ i, (fields (atSlot i)).Positive) ∧
    Compatible (fields 0).core (fun i => (fields (atSlot i)).core) ∧
    Calculation.ordinaryTuple (fun i => (fields (atSlot i)).core) b ∈ U ∧
    ∃ (ordinary : Set (Space n)) (free : Set (Space k))
      (within : ∀ i, Inside (fields i).core ordinary free),
      PacketRestriction (fields 0).core (recut (fields 0).core ordinary free (within 0)) ∧
      ∀ x ∈ productSet ordinary free, (fun i => (fields (atSlot i)).core.realFunction x) ∈ U := by
  let atoms (i : Fin s) := members (atSlot i)
  have cores (i : Fin s) : (atoms i).core = (fields (atSlot i)).core := same (atSlot i)
  have rooms (i : Fin s) : (fields 0).core.realDomain ⊆ (atoms i).core.realDomain := by
    rw [cores i]
    exact (sameRoom (atSlot i)).symm.subset
  have selected (i : Fin s) := laws (atSlot i)
  have positive (i : Fin s) : (fields (atSlot i)).Positive := by
    obtain ⟨-, -, -, -, bounded, -⟩ := wf
    exact analytic_operand_positive_on_tail current anchors (fields (atSlot i)) (atoms i) (cores i) (rooms i)
      (selected i).choose (bounded i) (hv i)
  have atBase : Calculation.ordinaryTuple (fun i => (fields (atSlot i)).core) b ∈ U :=
    analytic_operand_limits_mem_on_tail fields current anchors wf atSlot hv atoms cores rooms selected positive
  have compatible : Compatible (fields 0).core (fun i => (fields (atSlot i)).core) := by
    intro i
    refine ⟨?_, ?_, ?_, ?_, (sameRoom (atSlot i)).subset,
      fun R => ⟨R, R.refines_refl, fun Q => Eventually.of_forall fun a =>
        (sameRoom (atSlot i)).symm.subset (Q.point_admissible a)⟩⟩
    · exact (congrArg (fun K : PacketCore Tag F n b => K.backgroundAtlas) (cores i)).symm.trans
        (atoms i).backgroundAtlas_frame
    · exact (congrArg (fun K : PacketCore Tag F n b => K.background) (cores i)).symm.trans
        (atoms i).background_frame
    · exact (congrArg (fun K : PacketCore Tag F n b => K.logarithm) (cores i)).symm.trans
        (atoms i).logarithm_frame
    · exact (congrArg (fun K : PacketCore Tag F n b => K.realLift) (cores i)).symm.trans
        (atoms i).realLift_frame
  obtain ⟨r, W, _, tail, _, frame, _, admitted⟩ :=
    Target.analytic_product (fields 0).core (fun i => fields (atSlot i)) U wf.1 compatible selected positive atBase
  have within (i : Fin (t + 1)) : Inside (fields i).core (Metric.ball b r) W :=
    ⟨frame.1, frame.2.1, frame.2.2.1, frame.2.2.2.trans (sameRoom i).symm.subset⟩
  exact ⟨positive, compatible, atBase, Metric.ball b r, W, within, Target.FreeTails.restriction tail (within 0),
    fun _ hx => (admitted hx).2.2⟩

/-- The selected values and the complex data on the recut determine the
positive analytic operation on a common smaller product. The choice
of this product uses only the visible cores and their actual regime.
Source: `04-calculus.tex:197–241,557–615,623–652`. -/
theorem exists_analyticOperation_of_occurrences_on_tail {t : ℕ}
    (fields : Fin (t + 1) → RealPacketField Tag F n b) (current : PacketRegimeWitness (fields 0).core)
    {skipped : ℕ} (anchors : ∀ a, current.point a = B.point (a + skipped))
    (members : Fin (t + 1) → FrameAtom (fields 0).core)
    (same : ∀ i, (members i).core = (fields i).core)
    (laws : ∀ i, ComplexDatumLaw (fields i).core)
    (restrict : ∀ {ordinary : Set (Space n)} {free : Set (Space k)}
      (within : ∀ i, Inside (fields i).core ordinary free),
      PacketRegimeWitness (recut (fields 0).core ordinary free (within 0)) →
        ∀ i, ComplexDatumLaw (recut (fields i).core ordinary free (within i)))
    (sameRoom : ∀ i, (fields i).core.realDomain = (fields 0).core.realDomain)
    {g : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} {args : Fin s → PacketFormula (d + 1) n m k}
    (wf : Stage.wellFormed Y B (.analytic s g U args)) (atSlot : Fin s → Fin (t + 1))
    (hv : ∀ i, EqOn (fields (atSlot i)).value (value Y (args i)) (fields (atSlot i)).core.realDomain) :
    ∃ (ordinary : Set (Space n)) (free : Set (Space k))
      (within : ∀ i, Inside (fields i).core ordinary free),
      let C := recut (fields 0).core ordinary free (within 0)
      ∃ (_regime : PacketRegimeWitness C) (A : PacketTuple C s)
        (coeff : ∀ i, ZeroCoefficientData (A.core i)) (H : RegularOperation A coeff) (rm : Room A H.domain),
        A.core = (fun i => recut (fields (atSlot i)).core ordinary free (within (atSlot i))) ∧
        (∀ i, (A.core i).tree.array.IsPositive) ∧ H.value = g ∧ H.domain = U ∧
        rm.ordinary = ordinary ∧ rm.free = free ∧
        PacketRestriction (fields 0).core (core H rm) ∧
        Calculation.analyticStep (fields 0).core (fun i => (fields (atSlot i)).core) g U (core H rm) := by
  obtain ⟨positive, compatible, atBase, ordinary, free, within, cut, admitted⟩ :=
    analytic_commonProduct_of_occurrences_on_tail fields current anchors members same laws sameRoom wf atSlot hv
  obtain ⟨_, regime, _⟩ := Hilbert16.EliminationCharts.packetRestriction_regime_tail_exists cut current
    (PacketRequest.nonempty m n k b).some
  let C := recut (fields 0).core ordinary free (within 0)
  let A : PacketTuple C s :=
    Hilbert16.CleanRoom.tuple (fields 0).core ordinary free (fun i => (fields (atSlot i)).core) compatible
      (fun i => within (atSlot i)) (within 0) (fun i => restrict within regime (atSlot i))
  have agree (i : Fin s) : ((A.core i).tree.array true).coeff 0 = ((A.core i).tree.array false).coeff 0 := by
    obtain ⟨L⟩ := limit_of_positive (fields (atSlot i)) (laws (atSlot i)) (positive i)
    exact (L.zero_coefficient true).trans (L.zero_coefficient false).symm
  let coeff (i : Fin s) : ZeroCoefficientData (A.core i) := ZeroCoefficientData.ofCoefficients (agree i)
  let H : RegularOperation A coeff := ⟨U, wf.1, g, wf.2.1, atBase⟩
  let rm : Room A H.domain :=
    { ordinary := ordinary
      free := free
      ordinary_open := (within 0).1
      contains := (within 0).2.1
      free_open := (within 0).2.2.1
      frame := subset_rfl
      members := fun _ => subset_rfl
      admitted := admitted }
  have recutCompatible : Compatible C A.core := by
    intro i
    exact ⟨A.backgroundAtlas i, A.background i, A.logarithm i, A.lift i, subset_rfl,
      fun R => ⟨R, R.refines_refl, fun Q => Eventually.of_forall Q.point_admissible⟩⟩
  have rule : Calculation.analyticStep (fields 0).core (fun i => (fields (atSlot i)).core) g U (core H rm) :=
    Calculation.analyticStep_of_recut compatible (within 0) (fun i => within (atSlot i))
      (core_analyticStep H rm C recutCompatible positive wf.2.2.1)
  exact ⟨ordinary, free, within, regime, A, coeff, H, rm, rfl, positive, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, cut.real_subset, cut.cofinal⟩, rule⟩

end Hilbert16.CleanRoom.PacketFormula
