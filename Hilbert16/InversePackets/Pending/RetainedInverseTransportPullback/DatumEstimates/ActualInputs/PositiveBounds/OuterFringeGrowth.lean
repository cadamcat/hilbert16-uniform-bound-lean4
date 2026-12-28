import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ResponseDeterminations
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ResponseWindows
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.GrowthBounds
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Transport of planned growth above the good contour -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Numerical comparisons are unchanged by a response on the same reference
logarithms and anchor. Source: 03-separation.tex:93–109. -/
private theorem comparison_eq_of_sameInputs {T U : PacketTest F n b R}
    (hsame : T.SameInputs U) (e : RateExpression m) (u : ℝ) :
    e.eval T.path u = e.eval U.path u := by
  rcases hsame with ⟨_, hlog, _, _, ha, _⟩
  induction e <;> simp only [RateExpression.eval, FreePath.rate, FreePath.scale,
    hlog, ha, *]

/-- On the part of the original fringe at or above the good contour, a
response retains every point past the seed's anchor where the response's
threshold holds. Room starts use the common forward ray.
Source: 03-separation.tex:93–95,106–109,132–147. -/
theorem response_retains_outer_fringe {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (O : PacketResponse A E)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((A.test i).geometry.room sign j).fringe)
    (outer : ((A.test i).geometry.room sign j).good z.re ≤ signedHeight sign z)
    (retained : j ∈ R.retainedJoins)
    (anchor : (A.test i).workingAnchor ≤ z.re)
    (ready : O.threshold.Ready (A.test i).path z.re) :
    z ∈ ((O.family.test i).geometry.room sign j).fringe := by
  let T := A.test i
  let U := O.family.test i
  have hray := O.full_forward_ray i z.re
    ((sub_lt_self _ R.backstep_positive).trans_le anchor) ready sign
  have hstart : (U.geometry.room sign j).start < z.re := by
    rw [U.geometry.common_start sign j, ← U.geometry.common_start sign C.firstBand]
    exact (show (z.re : ℂ) ∈ (U.geometry.room sign C.firstBand).domain from hray).1
  obtain ⟨⟨_, hgood⟩, hside⟩ := O.contours i sign j z.re hstart hz.1.1
  replace hgood := hgood retained
  let V := U.geometry.room sign j
  have hgood_le : V.good z.re ≤ signedHeight sign z := by
    rw [show V.good z.re = (T.geometry.room sign j).good z.re from hgood]
    exact outer
  have hside_le : signedHeight sign z ≤ V.side z.re := by
    rw [show V.side z.re = (T.geometry.room sign j).side z.re from hside]
    exact hz.2.2
  have hordered := V.ordered z.re hstart
  have hcollar := V.collar_positive z.re hstart
  have hwidth := V.side_positive z.re hstart
  refine ⟨⟨hstart, ?_, ?_⟩, ?_, hside_le⟩
  · linarith [hordered.1]
  · linarith [hordered.2.2]
  · linarith

/-- The next-band raw jet read on a planned response is the jet on the
original test wherever both own-band evaluations are defined.
Source: 03-separation.tex:93–109; 04-calculus.tex:90–109. -/
private theorem response_raw_jet_eq {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (O : PacketResponse A E)
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (word : List (ComplexDerivativeSlot (n + k)))
    (z : ℂ) (hz : z ∈ (O.evaluation i).domain sign ⟨j.castSucc, α⟩)
    (hz₀ : z ∈ (E i).domain sign ⟨j.castSucc, α⟩) :
    ((O.evaluation i).raw sign ⟨j.castSucc, α⟩).jet word z =
      ((E i).raw sign ⟨j.castSucc, α⟩).jet word z := by
  let g := C.raw sign ⟨j.castSucc, α⟩
  let e₁ := (O.evaluation i).raw sign ⟨j.castSucc, α⟩
  let e₂ := (E i).raw sign ⟨j.castSucc, α⟩
  have hlift : e₁.lift = e₂.lift :=
    ((O.evaluation i).raw_lift sign j α).trans
      ((O.lifts i sign j).trans ((E i).raw_lift sign j α).symm)
  have hin := (O.same_inputs i).input_eq z
  obtain ⟨r⟩ := e₁.sample_representative hz
  let r₂ : RepresentativeAt g e₂.lift ((A.test i).input z) :=
    ⟨r.representative, hin.symm ▸ r.contains, r.same_lift.trans hlift⟩
  rw [evaluation_jet_at_representative e₁ hz r word,
    evaluation_jet_at_representative e₂ hz₀ r₂ word]
  change complexIndependentJet word (g.value r.representative) ((O.family.test i).input z) =
    complexIndependentJet word (g.value r.representative) ((A.test i).input z)
  rw [hin]

/-- Read the outer fringe through the planned response on the interval
retained from the original family. Both families cover their own
representatives there, with the same input and the original tag.
Source: 03-separation.tex:91–109,132–147 and
04-calculus.tex:46–77,95–109,299–304. -/
theorem planned_outer_fringe_growth (D : PacketData C) {Q : PacketRequest m n k b}
    (A : ControlledPacketTests F b (D.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    (cover : A.Covers (D.plan Q).comparisons) (rooms : D.familyRooms Q ι A)
    (available : PacketFamilyCoverage A E)
    (kept : (D.planned_response Q ι A cover rooms (fun i => (E i).flag)).CoversSeedWindow)
    (L : PacketRequest m n k b) (hL : L.GrowthExtension Q)
    {K p : ℝ} (hK : 0 ≤ K) (hK' : D.uniform_forward_anchors.growthBound L ≤ K) (hp : 0 < p)
    (hside : 2 * (K + 1) / p ≤ (D.plan Q).working.minimumSideWeight) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (α : Space (j.val + 1)),
        (sign, (⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) ∈ L.labels →
        ∀ word ∈ L.derivatives, ∀ z,
          z ∈ ((A.test i).geometry.room sign j).fringe →
          ((A.test i).geometry.room sign j).good z.re ≤ signedHeight sign z →
          j ∈ (D.plan Q).working.retainedJoins →
          (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
          logPlusNorm (((E i).raw sign ⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩).jet word z) ≤
            p * (((A.test i).geometry.determination sign j).scale j z).re + K := by
  let O : PacketResponse A E := D.planned_response Q ι A cover rooms (fun i => (E i).flag)
  obtain ⟨left, paid, original⟩ := available
  obtain ⟨Hg, hg, growth⟩ := labelGrowth_mono_constant
    (D.planned_growth Q ι A cover rooms (fun i => (E i).flag) L hL) hK'
  obtain ⟨Hm, hm, margin⟩ :=
    next_phase_growth_at_margin O.bounds.toUniformPacketBounds K hK p hp hside
  let demands : RateThreshold m :=
    ⟨O.bounds.threshold.comparisons ++ (Hg.comparisons ++ Hm.comparisons)⟩
  have within : ∀ e ∈ demands.comparisons,
      ∃ t ∈ O.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with first | rest
    · exact O.bounds.threshold_expressions e first
    exact (List.mem_append.mp rest).elim (hg e) (hm e)
  obtain ⟨right, fromA, retained, interval⟩ := O.jointWindow kept demands within
  let both : RateThreshold m := ⟨left.comparisons ++ right.comparisons⟩
  refine ⟨both, fun e he => (List.mem_append.mp he).elim (paid e) (fromA e), ?_⟩
  intro i sign j hj α hα word hw z hz outer keptJoin anchor ready
  have start := (sub_le_self _ (D.plan Q).working.backstep_nonnegative).trans anchor
  have hr : right.Ready (A.test i).path z.re :=
    fun e he => ready e (List.mem_append_right _ he)
  have old := original i z ⟨start, fun e he => ready e (List.mem_append_left _ he)⟩
  have window := interval i z.re ⟨start,hr⟩
  have ray := retained i z.re hr
  have here := response_retains_outer_fringe O i sign j z hz outer keptJoin anchor ray
  let l : Fin m := ⟨j.val + 1,hj⟩
  have below := (fringe_subset_next_belowSide (O.family.test i).geometry hj here).1
  have before := (fringe_subset_next_belowSide (A.test i).geometry hj hz).1
  have onResponse := growth.raw_growth i sign l α word hw z
    ⟨⟨below, window.1, fun e he => window.2 e
      (List.mem_append_right _ (List.mem_append_left _ he))⟩,
      Or.inl ⟨l, α, rfl, hα, below⟩⟩
  have upper := margin i sign j hj z here
    (fun e he => window.2 e (List.mem_append_left _ he))
    (fun e he => window.2 e (List.mem_append_right _ (List.mem_append_right _ he)))
    _ onResponse
  have member := (hL.refines.trans (D.plan Q).refines).1 hα
  have value := response_raw_jet_eq O i sign l α word z
    ((O.seed_coverage i z ⟨start, ray⟩).1 sign _ (Or.inl ⟨l, α, rfl, member, below⟩))
    (old.1 sign _ (Or.inl ⟨l, α, rfl, member, before⟩))
  rw [value, (O.determination_values_eq i sign j j z here.1).2.1] at upper
  exact upper

end Hilbert16.InversePackets.DatumEstimates
