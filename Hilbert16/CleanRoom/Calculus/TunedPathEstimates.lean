import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DependentColumnJets
import Hilbert16.CleanRoom.Calculus.PreparedNativeExceptionalRates
import Hilbert16.CleanRoom.Calculus.PreparedNativeRealTransfer
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.CleanRoom.Calculus.TrialRealColumn
import Hilbert16.CleanRoom.Calculus.TrialRealJets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.TunedTrialColumn
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
/-! # The path estimates of trials on the tuned paths of a family

The constants, the exponents and the moduli are chosen from the family, the background bound and
the finite order, before the member, its background and its start.
Source: `02-flags.tex:289–336,352–407,409–552,793–835`; `04-calculus.tex:46–77,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimates
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- The path estimates of trials on the tuned paths of every family with a given common bound, polylog exponent and
floor of the anchors: the constants, the exponents and the moduli are fixed by these, the background bound, the width and
the finite order, before the family; the threshold is chosen with the family.
Source: `02-flags.tex:289–336,352–407,409–552,793–835`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_tunedPathEstimates_uniform (anchors : PacketRegimeWitness C) {M width : ℝ} (hM : 0 < M)
    (positive : 0 < width) (N : ℕ) (common : ℝ) (polylog : ℕ) (anchor : ℝ) :
    ∃ (clock constant : ℝ) (power : ℕ) (error : VanishingModulus) (exceptional : ℕ → VanishingModulus),
      0 < constant ∧ ∀ {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
      2 ≤ R.jetOrder → max N 2 ≤ R.jetOrder + R.taylorOrder → (∀ a, TunedFreeRules (A.test a).path) →
      A.commonBound ≤ common → A.polylogBound ≤ polylog → A.anchorFloor ≤ anchor →
      ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a (Q : FreePath F) (D : BandDetermination Q) (start : ℝ),
        RunsBeyond (A.test a).path M (max N 2) Q start → Q.domain = univ →
        (A.test a).workingAnchor - R.backstep ≤ start → clock ≤ start →
        (∀ u, start < u → H.Ready (A.test a).path u) →
        (∀ u, start < u → TrialBackground Q D u M width) →
        (∀ i, ∃ c : ℝ, ∀ z : ℂ, start < z.re → |z.im| < width →
          ‖fderiv ℝ (fun w => D.background w i) z 1 +
            Complex.I * fderiv ℝ (fun w => D.background w i) z Complex.I‖ ≤ c * |z.im|) →
        ∃ L : PathEstimates Q (fun _ _ => D) N 4 start,
          L.constant = constant ∧ L.polylogPower = power ∧ L.error = error ∧
            L.exceptional_error = exceptional := by
  obtain ⟨K, p, K1, KA', pA', columnsAll⟩ := controlledFamily_runsAt_column_uniform (F := F) anchors hM common polylog
  have K0 : 0 ≤ K := zero_le_one.trans K1
  obtain ⟨Kx, Ex, Kx2, marks⟩ := nativeExceptionalEstimates F K0 (le_max_left 0 anchor) p
  have Kx0 : 0 < Kx := zero_lt_two.trans_le Kx2
  obtain ⟨floor, clock, L, power, error, floor2, Lpos, assemble⟩ :=
    trialPathEstimates F K1 hM.le positive p N
  refine ⟨clock, max L Kx, power, error, Ex, Lpos.trans_le (le_max_left _ _),
    fun {n b R ι} A order orders tuned commonLe polylogLe anchorLe => ?_⟩
  have KA : A.commonBound ≤ K := commonLe.trans KA'
  have pA : A.polylogBound ≤ p := polylogLe.trans pA'
  obtain ⟨H, common, column⟩ := columnsAll A order commonLe polylogLe floor
  refine ⟨H, common, ?_⟩
  intro a Q D start over whole cut late ready background defect
  let old := A.test a
  have pastOld (u : ℝ) (hu : start < u) : old.path.start < u := (old.path_backstep.trans cut).trans_lt hu
  have pastQ (u : ℝ) (hu : start < u) : Q.start < u := over.start ▸ pastOld u hu
  have col (u : ℝ) (hu : start < u) : TrialColumn Q u floor K p :=
    column a u (cut.trans_lt hu) (ready u hu) Q (over.at hu)
  have tunedQ := over.tuned (tuned a)
  -- the divergences
  let P := FreePath.withReferenceBackground old.path Q.referenceBackground Q.referenceBackground_smooth
  obtain ⟨nodes, gaps⟩ := controlledFamily_preparedRealDivergence anchors A a hM Q.referenceBackground
    Q.referenceBackground_smooth ((eventually_gt_atTop start).mono fun t past l => over.value t past l)
  have same : ∀ᶠ u in atTop, ∀ i, P.referenceLog i u = Q.referenceLog i u ∧ P.rate i u = Q.rate i u := by
    filter_upwards [eventually_gt_atTop start] with u hu i
    have h := FreePath.native_log_rate_eq Q P over.free rfl (pastQ u hu) (pastOld u hu) i
    exact ⟨h.1.symm, h.2.symm⟩
  obtain ⟨seq, q, B, tuning, rules, small⟩ := over.tuned (tuned a)
  have entering (u : ℝ) (hu : start < u) := by
    have c := col u hu
    have one : (1 : ℝ) ≤ floor := by linarith only [floor2]
    refine marks Q seq q B tuning rules small over.dependent ?_ u (pastQ u hu)
      (fun i => ⟨one.trans (c.column.value i), one.trans (c.speed i)⟩) (fun i j o => ⟨?_, c.column.order i j o⟩)
      c.rate_upper c.source
    · rw [over.anchor]
      exact (neg_le_neg (anchorLe.trans (le_max_right _ _))).trans (A.anchor_floor a)
    · rcases o.lt_or_eq with strict | equal
      · linarith only [c.column.gap i j strict, floor2]
      · rw [equal]
  obtain ⟨E, c1, c2, c3, c4⟩ := assemble Q D start Kx Ex (over.start ▸ old.path_backstep.trans cut) late
    tunedQ.follows whole
    (fun i => ((nodes i).1.congr' (same.mono fun u h => (h i).1)))
    (fun i => ((nodes i).2.congr' (same.mono fun u h => (h i).2)))
    (fun i j o => (gaps i j o).1.congr' (same.mono fun u h => by rw [(h i).1, (h j).1]))
    col
    (fun u hu => {
      free := fun l r hr hrN => by
        have room : (old.geometry.room true old.path.smallestNode).start < u := by
          rw [old.geometry.common_start, old.geometry_backstep]
          exact cut.trans_lt hu
        have h := old.geometry.reference_jet_bounds true old.path.smallestNode (F.freeNode l) r u hr
          (hrN.trans (orders.trans old.geometry_order)) room
        rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal r _) u, Complex.norm_real, Real.norm_eq_abs] at h
        rw [over.real l]
        have one : 1 ≤ old.path.referenceLog (F.freeNode l) u :=
          (old.geometry.reference_positive true old.path.smallestNode _ u room).le
        exact h.trans (polylog_enlarge one old.geometry.constant_positive.le ((A.geometry_bound a).trans KA)
          ((A.polylog_bound a).trans pA))
      freeGap := fun l l' o r hr hrN => by
        have room : (old.geometry.room true old.path.smallestNode).start < u := by
          rw [old.geometry.common_start, old.geometry_backstep]
          exact cut.trans_lt hu
        have h := old.geometry.gap_jet_bounds true old.path.smallestNode (F.freeNode l) (F.freeNode l') r u o hr
          (hrN.trans (orders.trans old.geometry_order)) room
        rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal r _) u, Complex.norm_real, Real.norm_eq_abs] at h
        rw [over.real l, over.real l']
        have c := (col u hu).column.gap _ _ o
        rw [over.real l, over.real l'] at c
        exact h.trans (polylog_enlarge (by linarith only [c, floor2]) old.geometry.constant_positive.le
          ((A.geometry_bound a).trans KA) ((A.polylog_bound a).trans pA))
      background := fun i r hr hrN => over.jets u hu i r hr hrN })
    background defect
    (fun j h loss u hu => (entering u hu j h).1 loss)
    (fun _ j h u hu large => (entering u hu j h).2 large) Kx0
  exact ⟨E, c1, c2, c3, c4⟩


/-- The path estimates of trials on the tuned paths of a family: the constants, the exponents and the moduli are chosen
from the family, the background bound and the finite order, before the member, its background and its start.
Source: `02-flags.tex:289–336,352–407,409–552,793–835`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_tunedPathEstimates (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (order : 2 ≤ R.jetOrder)
    (tuned : ∀ a, TunedFreeRules (A.test a).path) {M width : ℝ} (hM : 0 < M) (positive : 0 < width)
    (N : ℕ) (orders : max N 2 ≤ R.jetOrder + R.taylorOrder) :
    ∃ (H : RateThreshold m) (clock constant : ℝ) (power : ℕ) (error : VanishingModulus)
      (exceptional : ℕ → VanishingModulus), CommonFar A H ∧ 0 < constant ∧
      ∀ a (Q : FreePath F) (D : BandDetermination Q) (start : ℝ),
        RunsBeyond (A.test a).path M (max N 2) Q start → Q.domain = univ →
        (A.test a).workingAnchor - R.backstep ≤ start → clock ≤ start →
        (∀ u, start < u → H.Ready (A.test a).path u) →
        (∀ u, start < u → TrialBackground Q D u M width) →
        (∀ i, ∃ c : ℝ, ∀ z : ℂ, start < z.re → |z.im| < width →
          ‖fderiv ℝ (fun w => D.background w i) z 1 +
            Complex.I * fderiv ℝ (fun w => D.background w i) z Complex.I‖ ≤ c * |z.im|) →
        ∃ L : PathEstimates Q (fun _ _ => D) N 4 start,
          L.constant = constant ∧ L.polylogPower = power ∧ L.error = error ∧
            L.exceptional_error = exceptional := by
  obtain ⟨clock, constant, power, error, exceptional, positiveC, uniform⟩ :=
    controlledFamily_tunedPathEstimates_uniform (F := F) anchors hM positive N A.commonBound A.polylogBound A.anchorFloor
  obtain ⟨H, common, estimates⟩ := uniform A order orders tuned le_rfl le_rfl le_rfl
  exact ⟨H, clock, constant, power, error, exceptional, common, positiveC, estimates⟩

#print axioms controlledFamily_tunedPathEstimates_uniform
#print axioms controlledFamily_tunedPathEstimates

end Hilbert16.CleanRoom
