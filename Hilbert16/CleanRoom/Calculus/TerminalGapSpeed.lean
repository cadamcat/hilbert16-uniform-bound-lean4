import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberSpeedPremise
import Hilbert16.CleanRoom.Calculus.PreparedAdjacentFreeGap
import Hilbert16.CleanRoom.Calculus.PreparedDependentRelativeGap
import Hilbert16.CleanRoom.Calculus.PreparedFreeBoundaryFloor
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
import Hilbert16.CleanRoom.Calculus.PreparedSaturatedBoundary
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.ReferenceValuesAt
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Relative speeds of consecutive flag gaps

The four kinds of adjacent nodes have a uniform relative speed after
rate and gap thresholds. The thresholds account for the ordinary
background and the later scales. Source: `02-flags.tex:409–505`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The angular controls already give a relative speed on the whole room. -/
theorem gapSpeedBelow_of_geometry (A : ControlledPacketTests F b R ι) (L : ℝ) :
    GapSpeedBelow A A.commonBound L := by
  intro a i next t past _ _
  let T := A.test a
  have atRoom : (T.geometry.room true i).start < t := by
    rwa [T.geometry.common_start]
  exact (T.geometry.relative_gap_speed true i i next t atRoom).trans
    (mul_le_mul_of_nonneg_right (A.geometry_bound a)
      (T.geometry.rates_positive true ⟨i.val + 1, next⟩ t (by rwa [T.geometry.common_start])).le)

/-- Along the real ray the Taylor controls bound the ordinary reference
background and its first derivative by the common bound of the family. -/
theorem referenceBackground_first_le (A : ControlledPacketTests F b R ι)
    (a : ι) {t : ℝ} (past : (A.test a).geometry.commonStart < t) (l : Fin m) :
    |(A.test a).path.referenceBackground t l| ≤ A.commonBound ∧
      |deriv (fun u => (A.test a).path.referenceBackground u l) t| ≤ A.commonBound := by
  let T := A.test a
  let root : Fin m := ⟨0, Nat.zero_lt_of_lt l.isLt⟩
  let B := A.backgroundControl a true root l
  have room : (t : ℂ) ∈ (T.geometry.room true root).domain :=
    T.geometry.root_ray root rfl true t (by rwa [T.geometry.common_start])
  have cut : T.workingAnchor - R.backstep ≤ (t : ℂ).re := by
    rw [Complex.ofReal_re, ← T.geometry_backstep]
    exact past.le
  have domain : (t : ℂ) ∈ B.domain := A.background_domain a true root l ⟨room, cut⟩
  have column : ∃ v : ℝ, (t : ℂ) + Complex.I * v ∈ B.domain := ⟨0, by simpa using domain⟩
  have real : B.reference = fun u => (T.path.referenceBackground u l : ℂ) :=
    funext (A.background_reference a true root l)
  have jet (r : ℕ) (order : r ≤ R.taylorOrder + 1) :=
    (B.real_jet_bound r order t column).trans (A.background_bound a true root l)
  constructor
  · have h := jet 0 (Nat.zero_le _)
    simpa only [real, realJet, Function.iterate_zero, id_eq, Complex.norm_real, Real.norm_eq_abs] using h
  · have h := jet 1 (Nat.succ_le_succ (Nat.zero_le _))
    rw [real, Hilbert16.ImplicitRoots.realJet_ofReal] at h
    simpa only [iteratedDeriv_one, Complex.norm_real, Real.norm_eq_abs] using h

private theorem actualReferenceValues (P : FreePath F) {t : ℝ} (past : P.start < t) (i : Fin m) :
    let Q := FreePath.withReferenceBackground P P.referenceBackground P.referenceBackground_smooth
    Q.referenceLog i t = P.referenceLog i t ∧ Q.rate i t = P.rate i t :=
  FreePath.log_rate_eq_at (P := P) (Q := FreePath.withReferenceBackground P P.referenceBackground
    P.referenceBackground_smooth) rfl past past (fun _ => rfl) (fun _ => rfl) i

private theorem preparedAdjacent_relativeSpeed (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (rules : ∀ a, FollowsFreeRules (A.test a).path)
    (i j : Fin m) (next : j.val = i.val + 1) :
    ∃ (floor : ℝ) (H : RateThreshold m), CommonFar A H ∧
    ∀ a t, (A.test a).geometry.commonStart < t → H.Ready (A.test a).path t →
      ReferenceTailBounds (A.test a).path i t (max 1 floor) →
      ((A.test a).path.rate i t - (A.test a).path.rate j t) /
        ((A.test a).path.referenceLog i t - (A.test a).path.referenceLog j t) ≤ 6 * (A.test a).path.rate j t := by
  have after : i < j := Fin.lt_def.mpr (by omega)
  have tail_at {a : ι} {t v w : ℝ} (past : (A.test a).geometry.commonStart < t)
      (h : ReferenceTailBounds (A.test a).path i t v) (le : w ≤ v) :
      let P := (A.test a).path
      ReferenceTailBounds (FreePath.withReferenceBackground P P.referenceBackground P.referenceBackground_smooth) i t w := by
    have cut := (A.test a).geometry_backstep ▸ past
    have started := (A.test a).path_backstep.trans_lt cut
    refine ⟨fun l hl => ?_, fun l r hl hr => ?_⟩
    · rw [(actualReferenceValues _ started l).1, (actualReferenceValues _ started l).2]
      exact ⟨le.trans (h.1 l hl).1, le.trans (h.1 l hl).2⟩
    · rw [(actualReferenceValues _ started l).1, (actualReferenceValues _ started r).1,
        (actualReferenceValues _ started l).2, (actualReferenceValues _ started r).2]
      exact ⟨le.trans (h.2 l r hl hr).1, le.trans (h.2 l r hl hr).2⟩
  by_cases freeI : i ∈ range F.freeNode
  · obtain ⟨l, rfl⟩ := freeI
    by_cases freeJ : j ∈ range F.freeNode
    · obtain ⟨s, rfl⟩ := freeJ
      refine ⟨0, ⟨[]⟩, CommonFar.nil, fun a t past _ tail => ?_⟩
      let T := A.test a
      have cut := T.geometry_backstep ▸ past
      have started := T.path_backstep.trans_lt cut
      have speedOne q (hq : F.freeNode l < F.freeNode q) :=
        (le_max_left 1 (0 : ℝ)).trans (tail.1 _ hq).2
      have order q (hq : F.freeNode s ≤ F.freeNode q) : T.path.rate (F.freeNode q) t ≤ T.path.rate (F.freeNode s) t := by
        rcases hq.lt_or_eq with later | same
        · exact (T.geometry.real_rate_order true (F.freeNode l) _ _ t (by rwa [T.geometry.common_start]) later).le
        · rw [← same]
      obtain ⟨positive, _, estimate⟩ := FreePath.adjacentFreeGap_rateBounds T.path (rules a) next started speedOne order
      have relative := (div_le_iff₀ positive).mpr estimate
      exact relative.trans (by linarith [speedOne s after])
    · obtain ⟨floor, serve⟩ := controlledFamily_freeBoundary_relativeSpeed A (l := l) (i := j) next freeJ
        A.commonBound_positive
      refine ⟨floor, ⟨[]⟩, CommonFar.nil, fun a t past _ tail => ?_⟩
      let T := A.test a
      have cut := T.geometry_backstep ▸ past
      have started := T.path_backstep.trans_lt cut
      have h := serve a t cut T.path.referenceBackground T.path.referenceBackground_smooth
        (referenceBackground_first_le A a past) (tail_at past tail (le_max_right _ _))
      rw [(actualReferenceValues _ started (F.freeNode l)).1, (actualReferenceValues _ started j).1,
        (actualReferenceValues _ started (F.freeNode l)).2, (actualReferenceValues _ started j).2] at h
      exact h.trans (by linarith [(le_max_left 1 floor).trans (tail.1 j after).2])
  · by_cases freeJ : j ∈ range F.freeNode
    · obtain ⟨c, strict, positive, earlier⟩ := F.leading i freeI
      have child : LeadingChild F i c := ⟨freeI, strict, positive, earlier⟩
      obtain ⟨floor, H, common, serve⟩ := controlledFamily_preparedSaturatedBoundary anchors A next child freeJ
        A.commonBound_positive one_pos
      refine ⟨floor, H, common, fun a t past ready tail => ?_⟩
      let T := A.test a
      have cut := T.geometry_backstep ▸ past
      have started := T.path_backstep.trans_lt cut
      have bg := referenceBackground_first_le A a past i
      have h := (serve a t cut ready T.path.referenceBackground T.path.referenceBackground_smooth bg.1 bg.2
        (tail_at past tail (le_max_right _ _))).2.2
      rw [(actualReferenceValues _ started i).1, (actualReferenceValues _ started j).1,
        (actualReferenceValues _ started i).2, (actualReferenceValues _ started j).2] at h
      exact h
    · obtain ⟨floor, serve⟩ := dependentAdjacentGap_relativeSpeed anchors.flag next freeI freeJ
        (show 0 < 2 * A.commonBound by positivity [A.commonBound_positive])
      refine ⟨floor, ⟨[]⟩, CommonFar.nil, fun a t past _ tail => ?_⟩
      let T := A.test a
      have started := T.path_backstep.trans_lt (T.geometry_backstep ▸ past)
      have bgI := referenceBackground_first_le A a past i
      have bgJ := referenceBackground_first_le A a past j
      have tail' : ReferenceTailBounds T.path i t floor :=
        ⟨fun l hl => ⟨(le_max_right _ _).trans (tail.1 l hl).1, (le_max_right _ _).trans (tail.1 l hl).2⟩,
          fun l r hl hr => ⟨(le_max_right _ _).trans (tail.2 l r hl hr).1,
            (le_max_right _ _).trans (tail.2 l r hl hr).2⟩⟩
      exact (serve T.path t started tail'
        ((abs_sub _ _).trans (by linarith [bgI.1, bgJ.1]))
        ((abs_sub _ _).trans (by linarith [bgI.2, bgJ.2]))).2.2

/-- The constant six works simultaneously at all joins on the tail at
a rate and gap threshold. This choice is independent of the family. -/
theorem exists_relativeGapSpeed_far (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (rules : ∀ a, FollowsFreeRules (A.test a).path) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ a t,
      (A.test a).geometry.commonStart < t → H.Ready (A.test a).path t →
      ∀ i (next : i.val + 1 < m),
        let j : Fin m := ⟨i.val + 1, next⟩
        ((A.test a).path.rate i t - (A.test a).path.rate j t) /
          ((A.test a).path.referenceLog i t - (A.test a).path.referenceLog j t) ≤ 6 * (A.test a).path.rate j t := by
  classical
  let Adj := {ij : Fin m × Fin m // ij.2.val = ij.1.val + 1}
  choose floors gates common bound using
    fun x : Adj => preparedAdjacent_relativeSpeed anchors A rules x.1.1 x.1.2 x.2
  let L : ℝ := 1 + ∑ x : Adj, max 0 (floors x)
  have L1 : 1 ≤ L := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left 0 _)
  obtain ⟨H, Hfar, allFloors⟩ := controlledFamily_preparedAllFloors anchors A A.commonBound_positive
    (zero_lt_one.trans_le L1)
  let G : RateThreshold m := ⟨(Finset.univ : Finset Adj).toList.flatMap fun x => (gates x).comparisons⟩
  have Gfar : CommonFar A G := by
    intro comparison he
    obtain ⟨x, _, used⟩ := List.mem_flatMap.mp he
    exact common x comparison used
  refine ⟨⟨H.comparisons ++ G.comparisons⟩, Hfar.append Gfar, fun a t past ready i next => ?_⟩
  let j : Fin m := ⟨i.val + 1, next⟩
  let x : Adj := ⟨(i, j), rfl⟩
  let T := A.test a
  have cut := T.geometry_backstep ▸ past
  have started := T.path_backstep.trans_lt cut
  obtain ⟨readH, readG⟩ := (RateThreshold.ready_append H G).mp ready
  obtain ⟨rows, gaps⟩ := allFloors a t cut readH T.path.referenceBackground T.path.referenceBackground_smooth
    (referenceBackground_first_le A a past)
  have floorLe : max 1 (floors x) ≤ L := by
    refine max_le L1 ?_
    have h := Finset.single_le_sum (f := fun y : Adj => max 0 (floors y))
      (fun y _ => le_max_left 0 (floors y)) (Finset.mem_univ x)
    dsimp only [L]
    linarith [le_max_right 0 (floors x)]
  refine bound x a t past (fun d hd => readG d (List.mem_flatMap.mpr ⟨x, by simp, hd⟩)) ⟨?_, ?_⟩
  · intro l _
    have r := rows l
    rw [(actualReferenceValues _ started l).1, (actualReferenceValues _ started l).2] at r
    exact ⟨floorLe.trans r.1, floorLe.trans r.2⟩
  · intro l r _ before
    have q := gaps l r before
    rw [(actualReferenceValues _ started l).1, (actualReferenceValues _ started l).2,
      (actualReferenceValues _ started r).1, (actualReferenceValues _ started r).2] at q
    exact ⟨floorLe.trans q.1, floorLe.trans q.2⟩

/-- A cofinal tail starts after the rate and gap threshold of the relative
speed bound, so the bound holds throughout those members' rooms. -/
theorem exists_relativeGapSpeed_on_tail (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ℕ) (rules : ∀ a, FollowsFreeRules (A.test a).path)
    (forward : A.UniformClockFreeThresholds) :
    ∃ N : ℕ, GapSpeedBelow (A.reindex (fun q : ℕ => q + N)) 6 0 := by
  obtain ⟨H, common, speed⟩ := exists_relativeGapSpeed_far anchors A rules
  obtain ⟨N, ready⟩ := forward H common.clockFree common.expressions (R.backstep + 1) le_rfl
  refine ⟨N, fun q i next t past _ _ => ?_⟩
  have cut := (A.test (q + N)).geometry_backstep ▸ past
  exact speed (q + N) t past (ready _ (Nat.le_add_left _ _) t (by linarith)) i next

#print axioms gapSpeedBelow_of_geometry
#print axioms exists_relativeGapSpeed_far
#print axioms exists_relativeGapSpeed_on_tail

end Hilbert16.CleanRoom
