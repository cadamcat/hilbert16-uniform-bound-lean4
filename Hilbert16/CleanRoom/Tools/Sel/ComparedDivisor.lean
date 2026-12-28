import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.ComparedDivisor
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitLogRoom
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ChargedLower
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitLogCompare
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # The loss for an actual stored divisor, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,264–317,319–332,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw budget cnt size depth B : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time : ℕ → ℕ}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem comparedSel.transverse_size (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedSel fr V old after p proj time R.ambientReferenceTransverse pw budget γ)
    (equation : R.openingEquation V.earlier time) (enough : 2 ≤ budget) :
    ∃ K : ℝ, ∀ᶠ i in atTop, |V.atStart (E.anchors.point i) R.augmented.transverseIndex| ^ 1 ≤
      K * V.hitScale R.ambientReferenceTransverse i := by
  obtain ⟨u, a, hu, eq⟩ := equation.multiplier (V := V)
  have bound := row.transverse_close calculus enough hu eq
  have clock := row.2.2.2.1
  refine ⟨2 * (|a| + 1), ?_⟩
  have scale : V.hitScale R.ambientReferenceTransverse = R.referenceTransverse ∘ time :=
    R.selected_scale V.earlier clock
  rw [scale]
  filter_upwards [bound] with i hi
  have zero : R.zeroHit (time i) R.augmented.transverseIndex = 0 := by
    obtain ⟨_, _, _, _, zero⟩ :=
      Endpoint.restrict_inputAt R.augmented.2.2.2.1 R.augmented.2.2.2.2
    rw [zeroHit, Endpoint.inputAt_trans R.augmented.2.2.2.1 C.earlier, Function.comp_apply]
    exact zero _ _ rfl
  have h := (dist_le_pi_dist (V.atStart (E.anchors.point i)) (R.zeroHit (time i))
    R.augmented.transverseIndex).trans_lt (mem_ball.mp hi.1)
  rw [Real.dist_eq, zero, sub_zero, pow_one] at h
  rw [pow_one]
  exact h.le

theorem comparedSel.monomial_lower (calculus : Packages.FormulaPacketClosure source)
    (row : R.comparedSel fr V old after p proj time R.ambientReferenceTransverse pw budget γ)
    (equation : R.openingEquation V.earlier time) (enough : 2 ≤ budget) (power : 1 ≤ pw)
    (same : J.m = I.m) {ν : Space J.m} (moderate : Factors.moderate ν
      (fun t => J.field.scale (R.hit t)) R.referenceTransverse)
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i)) :
    LowerIn E.anchors.point (V.hitScale R.ambientReferenceTransverse) pw
      (frozenSlice (fun j => V.oldFree (fr j)) E.anchors.point) (B + 2)
      (fun _ => monomialValue I.field (ν ∘ Fin.cast same.symm) ∘ V.atStart) := by
  obtain ⟨u, a, hu, eq⟩ := equation.multiplier (V := V)
  obtain ⟨ratio, two⟩ := row.monomial_estimates calculus enough hu eq same moderate
  obtain ⟨_, _, strict, clock, _, _, _, lim, units, ⟨_, _, _, room, _⟩, _⟩ := row
  refine V.lower_at_start_sel calculus.2.2.2 lim units power room two ?_
  have scale : V.hitScale R.ambientReferenceTransverse = R.referenceTransverse ∘ time :=
    R.selected_scale V.earlier clock
  filter_upwards [ratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    strict.tendsto_atTop.eventually low, units,
    lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi hl hu hs
  have pos : 0 < monomialValue I.field (ν ∘ Fin.cast same.symm) (V.atStart (E.anchors.point i)) :=
    Real.exp_pos _
  have step := (div_lt_iff₀ pos).mp hi
  have exactScale : V.hitScale R.ambientReferenceTransverse i = R.referenceTransverse (time i) :=
    congrFun scale i
  rw [← exactScale] at hl
  have pay := mul_le_mul_of_nonneg_left hs.le (pow_nonneg hu.1.le B)
  rw [pow_succ]
  linarith [hl.trans step.le]

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.transverse_size
#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.monomial_lower
