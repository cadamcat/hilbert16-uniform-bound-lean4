import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.Tools.AcrossInputDerivatives
import Hilbert16.CleanRoom.Tools.ComparisonsAcross
import Hilbert16.CleanRoom.Tools.CorrectedLowerTangentCenter
import Hilbert16.CleanRoom.Tools.InverseRecordPowerCost
import Hilbert16.CleanRoom.Tools.InverseTangentAcross
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.LayoutTangentAt
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
import Hilbert16.CleanRoom.Tools.ThicknessInverseRecordsAt
import Hilbert16.CleanRoom.Tools.ThicknessTangentAcross
/-! # The measured inverse of the thickness lift across added free scales

The comparison on the original free slice gives a fixed power room for the
lifted member. Uniform second derivative bounds on this room transfer the
inverse Jacobian bound from the anchor. When the correction depth exceeds
the power of the lower inverse room, the lower records are measured at the
same free inputs. Otherwise the change in the free inputs is already small
at the correction depth, and the lower frozen record estimate suffices.
Source: `05-elimination.tex:495–506,935–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r}
  {old new : Powers} {order lowerOrder precision replay accuracy π₀ : ℕ}

def measuredSourceAcross (old new : Powers) (π₀ pw : ℕ) : ℕ :=
  max pw (max old.tangentSource (max π₀ (max (old.inverseDerivative 1) (new.inverseDerivative 1))))

private theorem frozenValue_cast {time : ℕ → ℕ} (kept : R.keepsAt M time)
    (clock : V.clock = R.clock) (i : ℕ) (j : Fin Y.k) :
    M.frozenValue i (Fin.cast R.center.2.1.symm j) = L.frozenValue (time i) j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, indices⟩ := kept
  have index : V.index i = X.indexAt Y R.center.2.2.2.1 (C.index (time i)) := by
    rw [Segment.index, clock, indices]
    exact R.aligned _
  change X.anchors.point (V.index i) (Fin.natAdd X.n (Fin.cast R.center.2.1.symm j)) =
    Y.anchors.point (C.index (time i)) (Fin.natAdd Y.n j)
  rw [index]
  exact Endpoint.restrict_anchors R.center.2.2.2.1 R.center.2.2.2.2 (C.index (time i))
    (Fin.natAdd X.n (Fin.cast R.center.2.1.symm j)) (Fin.natAdd Y.n j)
    (.inr (by
      have dim := R.center.1
      simp only [Fin.val_natAdd, Fin.val_cast]
      omega))

set_option maxHeartbeats 6000000 in
theorem measured_inverse_of_thickness_across {N trial : ℕ → ℕ}
    (calculus : Packages.FormulaPacketClosure source)
    (thick : R.mode.fresh = 1) (records : M.records = R.liftSlots L.records)
    (extra : M.exogenous = R.liftSlots L.exogenous)
    (one : 1 ≤ order) (lowerOne : 1 ≤ lowerOrder)
    (lower : L.Bounds R.referenceWidth lowerOrder old (some precision))
    (lowerAcross : L.RoomAcrossAdded R.referenceWidth π₀ ∧ L.RecordsAcrossAdded R.referenceWidth π₀ precision)
    (upper : M.Bounds (V.hitScale R.ambientReferenceWidth) order new none)
    (corrected : R.Corrected M R.ambientReferenceWidth old new replay)
    (compare : R.ComparisonsSel X.oldFree V R.ambientReferenceWidth N trial order replay)
    (large : old.tangentSource < replay) (enough : precision ≤ replay)
    (depth : accuracy + old.record 1 + old.inverseDerivative 1 + new.inverseDerivative 1 ≤ precision) :
    M.RoomAcrossAdded (V.hitScale R.ambientReferenceWidth) (measuredSourceAcross old new π₀ (N C.shape.length)) ∧
      M.RecordsAcrossAdded (V.hitScale R.ambientReferenceWidth) (measuredSourceAcross old new π₀ (N C.shape.length)) accuracy := by
  let pw := N C.shape.length
  let w := V.hitScale R.ambientReferenceWidth
  let radius := measuredSourceAcross old new π₀ pw
  let lowRadius := max π₀ (old.inverseDerivative 1)
  let shift := if lowRadius < replay then max old.tangentSource lowRadius else old.tangentSource
  have pay : shift < replay := by dsimp [shift]; split <;> omega
  have shiftLe : shift ≤ radius := by
    dsimp [shift, radius, measuredSourceAcross, lowRadius]
    split <;> omega
  have lowLe : lowRadius ≤ radius := by dsimp [radius, measuredSourceAcross, lowRadius]; omega
  have pwLe : pw ≤ radius := le_max_left _ _
  have highLe : max pw (new.inverseDerivative 1) ≤ radius := by dsimp [radius, measuredSourceAcross]; omega
  have frozenLe : old.tangentSource ≤ shift := by dsimp [shift]; split <;> omega
  have retain := compare.1.1
  have clock := compare.1.2.1
  obtain ⟨time, kept, strict, width, move⟩ :=
    corrected.lower_tangent_center (pw := shift) calculus thick extra clock pay
  obtain ⟨pos, lim⟩ := R.selected_width_limits calculus
  have lowerUnit : ∀ᶠ i in atTop, 0 < R.referenceWidth i ∧ R.referenceWidth i ≤ 1 :=
    pos.and (lim.eventually (gt_mem_nhds zero_lt_one) |>.mono fun _ h => h.le)
  have unit : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1 := by
    change ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceWidth i ∧ V.hitScale R.ambientReferenceWidth i ≤ 1
    rw [width]
    exact strict.tendsto_atTop.eventually lowerUnit
  have hits := corrected.1.1
  obtain ⟨c₁, K₁, hc₁, hK₁, lowerAll⟩ := lower.inverse_tangent_room lowerOne lowerUnit
  obtain ⟨c₂, K₂, hc₂, hK₂, acrossAll⟩ := L.inverse_tangent_across lowerAcross.1 lower lowerOne lowerUnit
  obtain ⟨c₃, K₃, hc₃, hK₃, recAll⟩ := lowerAcross.2
  obtain ⟨d, A₀, hd, hA₀, cmpAll⟩ := final_tangent_across_added hits kept thick extra one compare.2.1
  have room : M.RoomAcrossAdded w pw := ⟨d, hd, cmpAll.mono fun _ hi g hg hb z hz => (hi g hg hb z hz).1⟩
  obtain ⟨c₄, K₄, hc₄, hK₄, upperAll⟩ := M.inverse_tangent_across room upper one unit
  obtain ⟨c₅, A₁, hc₅, hA₁, jets⟩ := M.input_derivatives_across room unit
  have room' : M.RoomAcrossAdded w radius := by
    refine ⟨d, hd, ?_⟩
    filter_upwards [cmpAll, unit] with i hi hu g hg hb z hz
    have sub := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 pwLe) hd.le
    exact (hi g hg (fun j => (hb j).trans_le sub) z (mem_ball.mpr ((mem_ball.mp hz).trans_le sub))).1
  refine ⟨room', ?_⟩
  let b := min c₁ (min c₂ c₃)
  have hb : 0 < b := lt_min hc₁ (lt_min hc₂ hc₃)
  let c := min d (min c₄ (min c₅ (b / 2)))
  have hc : 0 < c := lt_min hd (lt_min hc₄ (lt_min hc₅ (half_pos hb)))
  have cbHalf : c ≤ b / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let K := max K₁ (max K₂ K₃)
  have hK : 0 < K := hK₁.trans_le (le_max_left _ _)
  let A := A₀ + A₁ * c
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨c, K + A * (1 + K * K) * K₄, hc, by positivity, ?_⟩
  filter_upwards [unit, cmpAll, upperAll, jets, strict.tendsto_atTop.eventually lowerAll,
    strict.tendsto_atTop.eventually acrossAll, strict.tendsto_atTop.eventually recAll, move.balls hb]
    with i hu hcmp htop hjets hlow hcross hrec hmove g root box z hz inside inv
  have width_i : w i = R.referenceWidth (time i) := congrFun width i
  have pow_nonneg_width (q : ℕ) : 0 ≤ w i ^ q := pow_nonneg hu.1.le q
  have inv_nonneg_width (q : ℕ) : 0 ≤ (w i ^ q)⁻¹ := inv_nonneg.mpr (pow_nonneg_width q)
  have shrink (d' : ℝ) (q : ℕ) (coef : c ≤ d') (nonneg : 0 ≤ d') (fit : q ≤ radius) :
      c * w i ^ radius ≤ d' * w i ^ q :=
    mul_le_mul coef (pow_le_pow_of_le_one hu.1.le hu.2 fit) (pow_nonneg hu.1.le _) nonneg
  have atCmp := shrink d pw (min_le_left _ _) hd.le pwLe
  have atTop := shrink c₄ (max pw (new.inverseDerivative 1))
    ((min_le_right _ _).trans (min_le_left _ _)) hc₄.le highLe
  obtain ⟨_, _, topLoss, _⟩ := htop g root (fun j => (box j).trans_le atTop)
    _ (mem_ball.mpr ((mem_ball.mp hz).trans_le atTop))
  have center : R.dropParameter z ∈ ball (L.anchor (time i)) (b * w i ^ shift) := by
    change ball (R.dropParameter (M.anchor i)) (b / 2 * R.referenceWidth (time i) ^ shift) ⊆
      ball (L.anchor (time i)) (b * R.referenceWidth (time i) ^ shift) at hmove
    rw [← width_i] at hmove
    apply hmove
    rw [mem_ball, dist_eq_norm, ← map_sub]
    have contract : ‖R.dropParameter (z - M.anchor i)‖ ≤ ‖z - M.anchor i‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
        simpa only [dropParameter, coordinateSelector_apply] using
          norm_le_pi_norm (z - M.anchor i) (R.dropPosition j)
    have sub := shrink (b / 2) shift cbHalf (half_pos hb).le shiftLe
    exact contract.trans_lt ((by rwa [← dist_eq_norm] : ‖z - M.anchor i‖ < c * w i ^ radius).trans_le sub)
  have lowBall (d' : ℝ) (q : ℕ) (hb' : b ≤ d') (hd' : 0 ≤ d') (fit : q ≤ shift) :
      R.dropParameter z ∈ ball (L.anchor (time i)) (d' * R.referenceWidth (time i) ^ q) := by
    rw [← width_i]
    exact mem_ball.mpr ((mem_ball.mp center).trans_le
      (mul_le_mul hb' (pow_le_pow_of_le_one hu.1.le hu.2 fit) (pow_nonneg hu.1.le _) hd'))
  let g' : Space Y.k := fun j => g (Fin.cast R.center.2.1.symm j)
  let f' := L.frozenValue (time i)
  let y := R.dropParameter z
  have chooseLower : ∃ v : Space Y.k,
      L.assembleAt v y ∈ D.field.core.realDomain ∧
      (fderiv ℝ (L.squareAt v) y).IsInvertible ∧
      ‖(fderiv ℝ (L.squareAt v) y).inverse‖ ≤ K * (w i ^ old.inverseDerivative 1)⁻¹ ∧
      ‖fderiv ℝ (L.outputAt v) y‖ ≤ K * (w i ^ old.record 1)⁻¹ ∧
      ‖L.pointRecords v y‖ ≤ K * w i ^ precision ∧
      ∀ u j, |M.tangentAt g z u (R.ambientSlot j) - L.tangentAt v y (R.dropParameter u) j| ≤
        A * w i ^ precision * ‖u‖ := by
    by_cases deep : lowRadius < replay
    · have lowFit : lowRadius ≤ shift := by simp only [shift, ite_eq_left deep, le_max_right]
      have hr (j : Fin k) : g' (Y.oldFree j) = f' (Y.oldFree j) := by
        obtain ⟨hk, keep⟩ := R.center.2.2.2.1.oldFree
        have eq : Fin.cast R.center.2.1.symm (Y.oldFree j) = X.oldFree j := by
          rw [← keep, Fin.cast_cast, Fin.cast_eq_self]
        exact (congrArg g eq).trans ((root j).trans ((congrArg (M.frozenValue i) eq).symm.trans
          (frozenValue_cast kept clock i (Y.oldFree j))))
      have nearBox (d' : ℝ) (q : ℕ) (hc' : c ≤ d') (hd' : 0 ≤ d') (fit : q ≤ radius) :
          ∀ j, dist (g' j) (f' j) < d' * R.referenceWidth (time i) ^ q := by
        intro j
        change dist (g (Fin.cast R.center.2.1.symm j)) (L.frozenValue (time i) j) <
          d' * R.referenceWidth (time i) ^ q
        rw [← width_i, ← frozenValue_cast kept clock i j]
        exact (box _).trans_le (shrink d' q hc' hd' fit)
      have cb : c ≤ b := cbHalf.trans (half_le_self hb.le)
      have bc₂ : b ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
      have bc₃ : b ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨there, invL, loss, out⟩ := hcross g' hr (nearBox c₂ lowRadius (cb.trans bc₂) hc₂.le lowLe)
        y (lowBall c₂ lowRadius bc₂ hc₂.le lowFit)
      have recordBound := hrec g' hr (nearBox c₃ π₀ (cb.trans bc₃) hc₃.le ((le_max_left _ _).trans lowLe))
        y (lowBall c₃ π₀ bc₃ hc₃.le ((le_max_left _ _).trans lowFit)) there invL
      rw [← width_i] at loss recordBound
      have cmp := (hcmp g root (fun j => (box j).trans_le atCmp)
        _ (mem_ball.mpr ((mem_ball.mp hz).trans_le atCmp))).2.2
      refine ⟨g', there, invL, loss.trans ?_, out.trans ?_, recordBound.trans ?_, fun u j => (cmp u j).trans ?_⟩
      · exact mul_le_mul_of_nonneg_right ((le_max_left K₂ K₃).trans (le_max_right _ _))
          (inv_nonneg_width (old.inverseDerivative 1))
      · have grow : 1 ≤ (w i ^ old.record 1)⁻¹ :=
          (one_le_inv₀ (pow_pos hu.1 _)).mpr (pow_le_one₀ hu.1.le hu.2)
        exact ((le_max_left K₂ K₃).trans (le_max_right K₁ (max K₂ K₃))).trans
          (le_mul_of_one_le_right hK.le grow)
      · exact mul_le_mul_of_nonneg_right ((le_max_right K₂ K₃).trans (le_max_right _ _))
          (pow_nonneg_width precision)
      · have scale := pow_le_pow_of_le_one hu.1.le hu.2 enough
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (le_add_of_nonneg_right (show 0 ≤ A₁ * c by positivity)) scale (pow_nonneg hu.1.le _) hA) (norm_nonneg _)
    · have replayLe : replay ≤ radius := (Nat.le_of_not_gt deep).trans lowLe
      obtain ⟨there, invL, loss, out, small⟩ := hlow y (lowBall c₁ old.tangentSource
        (min_le_left _ _) hc₁.le frozenLe)
      have recordBound := small precision rfl
      rw [← width_i] at loss out recordBound
      have topJet := shrink c₅ pw ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hc₅.le pwLe
      have g0box (d' : ℝ) (q : ℕ) (hd' : 0 < d') (j : Fin X.k) :
          dist (M.frozenValue i j) (M.frozenValue i j) < d' * w i ^ q := by
        rw [dist_self]
        exact mul_pos hd' (pow_pos hu.1 _)
      have cmp := (hcmp (M.frozenValue i) (fun _ => rfl) (g0box d pw hd)
        _ (mem_ball.mpr ((mem_ball.mp hz).trans_le atCmp))).2.2
      have near := M.assembleAt_mem_root_region i root (fun j => (box j).trans_le topJet)
        (mem_ball.mpr ((mem_ball.mp hz).trans_le topJet))
      have near₀ := M.assembleAt_mem_root_region i (g := M.frozenValue i) (fun _ => rfl)
        (g0box c₅ pw hc₅) (mem_ball.mpr ((mem_ball.mp hz).trans_le topJet))
      have lip := hjets.2.2 _ near _ near₀
      have distg : dist (M.assembleAt g z) (M.assembleAt (M.frozenValue i) z) < c * w i ^ radius :=
        (M.assembleAt_dist_free g (M.frozenValue i) z).trans_lt ((dist_pi_lt_iff (mul_pos hc (pow_pos hu.1 _))).mpr box)
      have tangentDiff : ‖M.tangentAt g z - M.tangentAt (M.frozenValue i) z‖ ≤ A₁ * (c * w i ^ precision) := by
        rw [M.tangentAt_eq_comp inside, M.tangentAt_eq_comp (hjets.1 near₀), ← sub_comp]
        refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) M.assembleLinear_norm).trans ?_)
        exact lip.trans (mul_le_mul_of_nonneg_left (distg.le.trans
          (shrink c precision le_rfl hc.le (enough.trans replayLe))) hA₁.le)
      have eq : (fun j => M.frozenValue i (Fin.cast R.center.2.1.symm j)) = f' :=
        funext (frozenValue_cast kept clock i)
      change ∀ u j, |M.tangentAt (M.frozenValue i) z u (R.ambientSlot j) -
        L.tangentAt (fun j => M.frozenValue i (Fin.cast R.center.2.1.symm j)) y (R.dropParameter u) j| ≤
          A₀ * w i ^ replay * ‖u‖ at cmp
      rw [eq] at cmp
      refine ⟨f', there, invL, loss.trans ?_, out.trans ?_, recordBound.trans ?_, fun u j => ?_⟩
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg_width (old.inverseDerivative 1))
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg_width (old.record 1))
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg_width precision)
      · let f := M.tangentAt g z - M.tangentAt (M.frozenValue i) z
        have diff := (norm_le_pi_norm (f u) (R.ambientSlot j)).trans
          ((f.le_opNorm u).trans (mul_le_mul_of_nonneg_right tangentDiff (norm_nonneg _)))
        change ‖M.tangentAt g z u (R.ambientSlot j) - M.tangentAt (M.frozenValue i) z u (R.ambientSlot j)‖ ≤ _ at diff
        rw [Real.norm_eq_abs] at diff
        have cmp' := (cmp u j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hu.1.le hu.2 enough) hA₀.le) (norm_nonneg _))
        exact (abs_sub_le _ _ _).trans ((add_le_add diff cmp').trans_eq (by dsimp [A]; ring))
  obtain ⟨v, there, invL, loss, out, small, tangent⟩ := chooseLower
  have bound := inverse_record_tangent_comparison_at (R := R) retain
    (fun j => congrArg (fun f : Fin e ↪ Fin (I.n+I.k) => f j) extra)
    (fun j => congrArg (fun f : Fin r ↪ Fin (I.n+I.k) => f j) records)
    inside there (mul_nonneg hA (pow_nonneg hu.1.le _)) (mul_nonneg hK.le (pow_nonneg hu.1.le _))
    tangent inv invL small
  refine bound.trans ?_
  calc
    _ ≤ K * w i ^ precision + A * w i ^ precision *
        (1 + K * (w i ^ old.record 1)⁻¹ * K * (w i ^ old.inverseDerivative 1)⁻¹) *
        (K₄ * (w i ^ new.inverseDerivative 1)⁻¹) := by
      have product : ‖fderiv ℝ (L.outputAt v) y‖ * ‖(fderiv ℝ (L.squareAt v) y).inverse‖ ≤
          K * (w i ^ old.record 1)⁻¹ * K * (w i ^ old.inverseDerivative 1)⁻¹ := by
        rw [mul_assoc (K * (w i ^ old.record 1)⁻¹)]
        exact mul_le_mul out loss (norm_nonneg _)
          (mul_nonneg hK.le (inv_nonneg_width (old.record 1)))
      have weight : 0 ≤ A * w i ^ precision := mul_nonneg hA (pow_nonneg_width precision)
      have factors : 0 ≤ K * (w i ^ old.record 1)⁻¹ * K * (w i ^ old.inverseDerivative 1)⁻¹ :=
        mul_nonneg (mul_nonneg (mul_nonneg hK.le (inv_nonneg_width (old.record 1))) hK.le)
          (inv_nonneg_width (old.inverseDerivative 1))
      exact add_le_add le_rfl (mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) product) weight)
        topLoss (norm_nonneg _) (mul_nonneg weight (add_nonneg zero_le_one factors)))
    _ ≤ _ := inverse_record_power_cost hu.1 hu.2 hK.le hA hK.le hK₄.le depth

#print axioms measured_inverse_of_thickness_across

end Hilbert16.CleanRoom.LiftRequest
