import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.EarlierFamilyTests
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WorkingCutLag
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawDepthPositive
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftSample
import Hilbert16.CleanRoom.Tools.JointLawWindowTrialPool
/-! # The common cofinal restriction of the ready two-point family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {R W : PacketRequest m n k b} {ι : Type}

/-- The selected samples use one fixed lag and one cofinal tail. The
rate and gap comparisons hold on the entire moved rays at that same
lag, for all levels eventually and for the selected finite threshold
on every returned member.
Source: `03-separation.tex:91–112,1335–1392`; `04-calculus.tex:46–77,695–817`. -/
theorem WindowLiftReference.select_readyWindows {s : ℝ} {s0 : 0 < s} {depth : RayDepth V.chart}
    {A : ControlledPacketTests F b W ι} {carried : V.Carries A} (B : WindowLiftReference depth A carried s0)
    {S : FlagSequence F} (sat : Saturated S) (room : OrdinaryRoom n b)
    {least sep step c Dfix : ℝ} (least0 : 0 < least) (sep0 : 0 < sep) (step0 : 0 ≤ step)
    (c1 : 1 ≤ c) (bound : A.commonBound ≤ c) (roomFit : W.ordinary.larger ⊆ room.smaller)
    (width : s + step + 10 ≤ Dfix) {buffer : ℕ} (buffered : ∀ i, (A.test i).geometry.bufferPower ≤ buffer)
    {H : RateThreshold m} (common : CommonFar B.family H)
    {Lc : ℝ} {sign : Bool} {j : Fin m} (i : ℕ → ι) (z : ℕ → ℂ)
    (held : ∀ q, z q ∈ usablePacketBand (A.test (i q)) sign j) (up : ∀ q, 0 ≤ signedHeight sign (z q))
    (dist : ∀ᶠ q in atTop, (A.test (i q)).workingAnchor - W.backstep + (Dfix + 2 * max Lc 0) ≤ (z q).re)
    (far : ∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re)
    (extra : ℕ → Prop) (extraFar : ∀ᶠ q in atTop, extra q) :
    ∃ (N : ℕ) (lag : ℝ) (target : ℕ → WindowTrialTarget (R := R) B.family room least sep step (buffer + 3)),
      Tendsto (fun q => (target q).start) atTop atTop ∧
      (∀ q, let u := target q; let p := z (q + N)
        u.member = i (q + N) ∧ u.start = p.re - lag + step + 2 ∧
        u.sign = sign ∧ u.band = j ∧ u.point.re = p.re ∧ (p.im ≠ 0 → u.point = p) ∧
        extra (q + N) ∧ (B.family.test u.member).workingAnchor ≤ p.re ∧
        u.start + 2 < p.re ∧ u.start + 2 + Lc ≤ p.re ∧
        (∀ hj : 0 < j.val, ((A.test (i (q + N))).geometry.room sign ⟨j.val - 1, by omega⟩).upper p.re ≤
          signedHeight sign p → u.second = sidePointBefore (A.test (i (q + N))) sign j hj p) ∧
        ∀ t, p.re - lag ≤ t → H.Ready (B.family.test u.member).path t) ∧
      ∀ H' : RateThreshold m, CommonFar B.family H' →
        ∀ᶠ q in atTop, ∀ t, (z (q + N)).re - lag ≤ t → H'.Ready (B.family.test (target q).member).path t := by
  have paste (q : ℕ) : (A.test (i q)).geometry.commonStart < (z q).re := by
    rw [← (A.test (i q)).geometry.common_start sign j]
    exact (held q).1.1
  have farReal := realColumn_tendsto_of_rateGapFar A i z paste far
  have farther (H' : RateThreshold m) (shape : ∀ e ∈ H'.comparisons, RateGapExpression e.1) :
      ∀ᶠ q in atTop, H'.Ready (B.family.test (i q)).path (z q).re := by
    filter_upwards [far H' shape] with q ready
    rw [B.path]
    exact (testAtEarlier_ready_iff (A.test (i q)) s0 (fun e he => (shape e he).clockFree) _).2 ready
  let length := max Lc 0 + step + 5
  obtain ⟨lag, long, short, lag0, back⟩ := exists_fixedLag_forward_atCut sat B.family B.floor length
  have length0 : 0 ≤ length := by dsimp [length]; linarith [le_max_right Lc 0]
  rw [max_eq_left length0] at short
  dsimp [length] at long short
  have allReady (H' : RateThreshold m) (common' : CommonFar B.family H') :
      ∀ᶠ q in atTop, ∀ t, (z q).re - lag ≤ t → H'.Ready (B.family.test (i q)).path t := by
    obtain ⟨HH, cH, ready⟩ := back H' common'
    filter_upwards [farther HH cH, dist] with q readyH d
    apply ready (i q) _ _ readyH
    change (B.family.test (i q)).workingAnchor - s + lag + 1 < (z q).re
    rw [B.cut]
    linarith [short, le_max_right Lc 0]
  have heightFar : ∀ᶠ q in atTop, A.angularHeightModulus.value (z q).re ≤ least :=
    farReal.eventually (A.angularHeightModulus.tends_zero.eventually (eventually_le_nhds least0))
  have bigFar : ∀ᶠ q in atTop, ∀ hj : 0 < j.val,
      sep * c ^ (2 * buffer + 4) * 2 ^ buffer ≤ (A.test (i q)).path.referenceLog ⟨j.val - 1, by omega⟩ (z q).re := by
    by_cases hj : 0 < j.val
    · let j₀ : Fin m := ⟨j.val - 1, by omega⟩
      let bound := sep * c ^ (2 * buffer + 4) * 2 ^ buffer
      filter_upwards [far ⟨[(RateExpression.logarithm j₀, bound)]⟩ (fun e he => by
        rw [List.mem_singleton.mp he]; exact Or.inl ⟨j₀, rfl⟩)] with q ready _
      exact ready _ (List.mem_singleton_self _)
    · exact Eventually.of_forall fun _ h => (hj h).elim
  obtain ⟨N, all⟩ := eventually_atTop.mp
    (dist.and (heightFar.and (bigFar.and (extraFar.and (allReady H common)))))
  let start (q : ℕ) := (z (q + N)).re - lag + step + 2
  have pay (q : ℕ) := all (q + N) (Nat.le_add_left N q)
  have fit (q : ℕ) : complexify ((A.test (i (q + N))).ordinary.real_reference (z (q + N)).re) ∈ room.smaller :=
    roomFit (real_reference_mem_larger (A.test (i (q + N))) (paste (q + N)))
  have choices (q : ℕ) := B.exists_trialTarget (R := R) (step := step) room least0 sep0 c1 bound (i (q + N)) (buffered (i (q + N)))
    (held (q + N)) (up (q + N)) (pay q).2.1 (pay q).2.2.1 (fit q) (start := start q)
    (by dsimp [start]; linarith [(pay q).1, short, le_max_right Lc 0])
    (by dsimp [start]; linarith [long, le_max_right Lc 0]) (by
      have tuned := (B.family.test (i (q + N))).working_anchor_after_tuning
      rw [B.anchor] at tuned
      dsimp [start]
      linarith [(pay q).1, short, le_max_right Lc 0, R.backstep_positive])
  choose target facts using choices
  refine ⟨N, lag, target, ?_, fun q => ?_, fun H' common' => ?_⟩
  · have diverges := (tendsto_atTop_add_const_right _ (-lag + step + 2)
      (farReal.comp (tendsto_add_atTop_nat N)))
    exact diverges.congr fun q => by rw [(facts q).2.1]; dsimp [start]; ring
  · obtain ⟨member, begin, signs, bands, column, matchPoint, earlier⟩ := facts q
    refine ⟨member, begin, signs, bands, column, matchPoint, (pay q).2.2.2.1, ?_, ?_, ?_, earlier, ?_⟩
    · rw [member, B.anchor]
      linarith [(pay q).1, le_max_right Lc 0]
    · rw [begin]
      dsimp [start]
      linarith [long, le_max_right Lc 0]
    · rw [begin]
      dsimp [start]
      linarith [long, le_max_left Lc 0]
    · rw [member]
      exact (pay q).2.2.2.2
  · filter_upwards [(tendsto_add_atTop_nat N).eventually (allReady H' common')] with q ready
    rw [(facts q).1]
    exact ready

#print axioms WindowLiftReference.select_readyWindows

end Hilbert16.CleanRoom.JointGrowth
