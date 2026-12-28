import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BackgroundJetComparison
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.ServedBackgrounds
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.RequestRooms.AngularRooms
/-! # Side bounds at anchor-window trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

def WindowInsideSideIn (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (weight₀ power₀ outer : ℝ) (ceiling : Fin m → ℝ) (side lead : ℝ) (jets : ℕ) (backstep : ℝ)
    (room : Set (ComplexSpace n)) : Prop :=
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ ceiling j) → jets ≤ R₁.jetOrder →
        jets ≤ R₁.taylorOrder → R₁.backstep < backstep → A.InAngularRooms →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ {near : Set (ComplexSpace n)} (X : WindowFrameTrials C near order A), X.box ⊆ room →
          ∃ far : RateThreshold m, CommonFar A far ∧
            ∀ i, X.ServedWith far lead i →
              weight₀ ≤ (A.test i).geometry.sideWeight → (A.test i).geometry.sidePower ≤ outer →
              InsideSide C weight₀ power₀ (X.sign i) (X.band i) (mark (A.test i).path.freeLog (X.sign i) (X.band i))
                (X.input i)

/-- A chart which serves one request of Taylor order at least seven in one neighbourhood, at a side weight and a lead,
keeps the trials of that neighbourhood served with the lead inside its sides, below the join angles and the backstep of
the request. Source: `02-flags.tex:581–634,659–697`; `04-calculus.tex:36–77,95–122,795–855`. -/
theorem JointGrowth.WindowServesRequestAt.insideSide {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near₀ : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b} {side lead : ℝ}
    (depth : 7 ≤ W.taylorOrder) (deep : 7 ≤ order) {weight₀ power₀ outer : ℝ}
    (weight0 : 0 ≤ weight₀) (strict : outer < power₀) (top : power₀ ≤ 4) (low : 2 ≤ power₀)
    (families : JointGrowth.WindowServesRequestAt C mark order power near₀ jets W side lead) :
    WindowInsideSideIn C mark order power weight₀ power₀ outer W.maximumJoinEpsilon side lead (max jets 7) W.backstep
      (W.ordinary.larger ∩ near₀) := by
  classical
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near X fit₁
  have fit : X.box ⊆ W.ordinary.larger := fit₁.trans inter_subset_left
  have depth₁ : 7 ≤ R₁.taylorOrder := (le_max_right _ _).trans taylor
  obtain ⟨first, commonFirst, admits⟩ := families A weight joins ((le_max_left _ _).trans jet)
    ((le_max_left _ _).trans taylor) back angular tuned inner less powers X (fit₁.trans inter_subset_right) fit
  let κ := {i // X.ServedWith first lead i}
  obtain ⟨S⟩ := admits κ Subtype.val fun a => a.property
  let L : ℝ := loweredBound W.taylorOrder S.actual.commonBound 2 + loweredBound R₁.taylorOrder A.commonBound 2
  have L0 : 0 ≤ L := (add_pos (loweredBound_positive two_pos S.actual.commonBound_positive)
    (loweredBound_positive two_pos A.commonBound_positive)).le
  obtain ⟨own, commonOwn, reads⟩ := controlledFamily_trialOwn_at A L0 weight0 strict top low
  obtain ⟨late, commonLate, floors⟩ := controlledFamily_lateFloors A 3 (show (0 : ℝ) < 1 / 100 by norm_num)
  refine ⟨⟨first.comparisons ++ (own.comparisons ++ late.comparisons)⟩,
    commonFirst.append (commonOwn.append commonLate), fun i ready weightLe powerLe => ?_⟩
  have here : X.ServedWith first lead i := ready.weaken fun e he => List.mem_append_left _ he
  have readyOwn : own.Ready (A.test i).path (X.point i).re := fun e he =>
    ready.ready e (List.mem_append_right _ (List.mem_append_left _ he))
  have readyLate : late.Ready (A.test i).path (X.point i).re := fun e he =>
    ready.ready e (List.mem_append_right _ (List.mem_append_right _ he))
  let a : κ := ⟨i, here⟩
  let T := S.actual.test a
  let z := X.point i
  let sign := X.sign i
  let j := X.band i
  have inside : z ∈ (T.geometry.room sign j).domain := (S.usable a).1
  have old := (X.usable i).1
  have past : (A.test i).path.start < z.re :=
    (A.test i).path_backstep.trans_lt ((A.test i).cut_lt_re_of_mem_room old)
  obtain ⟨error, nodes, _⟩ := floors i z.re past readyLate
  have thin : |z.im| < 1 := by
    have h := AngularGeometry.room_height_le (A.test i).geometry old
      ((A.geometry_error_le_of_mem_room old).trans error)
    refine h.trans_lt ?_
    rw [div_lt_one (by linarith [(nodes j).2])]
    linarith [(nodes j).2]
  have close (l : Fin m) : ‖(T.geometry.determination sign j).background z l -
      ((A.test i).geometry.determination sign j).background z l‖ ≤ L * |z.im| ^ 8 := by
    obtain ⟨B, bd, bv, br, bc⟩ := ControlledBackground.lower (S.actual.backgroundControl a sign j l) depth two_pos
      (S.actual.background_bound a sign j l)
    obtain ⟨B', bd', bv', br', bc'⟩ := ControlledBackground.lower (A.backgroundControl i sign j l) depth₁ two_pos
      (A.background_bound i sign j l)
    have half : z ∈ {z : ℂ | |z.im| < 2 / 2} := by
      change |z.im| < 2 / 2
      rwa [div_self two_ne_zero]
    have inB : z ∈ B.domain := by
      rw [bd]
      exact ⟨S.actual.background_domain a sign j l ⟨inside, T.cut_le_re_of_mem_room inside⟩, half⟩
    have inB' : z ∈ B'.domain := by
      rw [bd']
      exact ⟨A.background_domain i sign j l ⟨old, (A.test i).cut_le_re_of_mem_room old⟩, half⟩
    have ref : (S.actual.backgroundControl a sign j l).reference = fun t => (T.path.referenceBackground t l : ℂ) :=
      funext (S.actual.background_reference a sign j l)
    have ref' : (A.backgroundControl i sign j l).reference = fun t => ((A.test i).path.referenceBackground t l : ℂ) :=
      funext (A.background_reference i sign j l)
    have h := controlledBackground_difference_le B B' inB inB' (fun r hr => by
      rw [br, ref, br', ref']
      exact S.background_jets a l (hr.trans deep))
    rw [bv, S.actual.background_value a sign j l inside, bv', A.background_value i sign j l old] at h
    exact h.trans (mul_le_mul_of_nonneg_right (add_le_add bc bc') (by positivity))
  obtain ⟨_, _, barrier, large⟩ := reads i sign j z (X.usable i) readyOwn weightLe powerLe T.path (T.geometry.determination sign j)
    (T.geometry.domain_inside sign j inside) (congrFun (S.free_log a) z) fun l _ => close l
  have place : T.input z = X.input i := S.input_point a
  have lifts : (S.seed a).lift = mark (A.test i).path.freeLog := S.lifts a
  have found (l : Fin m) : ∃ r : RepresentativeAt (C.logarithm sign j l) (mark (A.test i).path.freeLog sign j) (X.input i),
      r.value = (T.geometry.determination sign j).logarithm l z := by
    obtain ⟨V, r, openV, hz, tag, read⟩ := ((S.seed a).logarithm sign j l).locally_represented z inside
    obtain ⟨dom, jets⟩ := read z ⟨hz, inside⟩
    refine ⟨⟨r, place ▸ dom, tag.trans ((S.seed a).logarithm_lift sign j l |>.trans (congrFun (congrFun lifts sign) j))⟩, ?_⟩
    have h := (jets []).symm.trans ((S.seed a).logarithm_identity sign j l z inside)
    change (C.logarithm sign j l).value r (T.input z) = _ at h
    rw [place] at h
    exact h
  choose f value using found
  refine ⟨f, by rw [value]; exact one_pos.trans_le large, ?_⟩
  rw [show (fun l => (f l).value) = fun l => (T.geometry.determination sign j).logarithm l z from funext value]
  rw [barrier_eq_logBarrier] at barrier
  exact one_pos.trans_le barrier

#print axioms JointGrowth.WindowServesRequestAt.insideSide

end Hilbert16.CleanRoom
