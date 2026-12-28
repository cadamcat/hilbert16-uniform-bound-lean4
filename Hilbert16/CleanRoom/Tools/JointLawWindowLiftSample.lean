import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWindowInputRead
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ServedCertifiedWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UsableWindowColumns
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSidePointApart
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowTrialPool
/-! # Eligible bounded trials on the original sample columns -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {R W : PacketRequest m n k b} {ι : Type}

/-- The smallest logarithm alone forces the sampled real columns to
recede when every finite rate and gap threshold is eventually ready.
Source: `02-flags.tex:288–295`; `03-separation.tex:91–112`. -/
theorem realColumn_tendsto_of_rateGapFar (A : ControlledPacketTests F b W ι) (i : ℕ → ι) (z : ℕ → ℂ)
    (past : ∀ q, (A.test (i q)).geometry.commonStart < (z q).re)
    (far : ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H.Ready (A.test (i q)).path (z q).re) :
    Tendsto (fun q => (z q).re) atTop atTop := by
  have hm := (A.test (i 0)).path.smallestNode.pos
  let last : Fin m := ⟨m - 1, by omega⟩
  rw [tendsto_atTop]
  intro t
  filter_upwards [far ⟨[(RateExpression.logarithm last, Real.exp t)]⟩ (fun e he => by
    rw [List.mem_singleton.mp he]; exact Or.inl ⟨last, rfl⟩)] with q ready
  have least : (A.test (i q)).path.smallestNode = last := by
    apply Fin.ext
    have h := (A.test (i q)).path.smallest_last
    change (A.test (i q)).path.smallestNode.val = m - 1
    omega
  have value := (A.test (i q)).path.smallest_log (z q).re ((A.test (i q)).geometry.path_start.trans_lt (past q))
  have low := ready _ (List.mem_singleton_self _)
  change Real.exp t ≤ (A.test (i q)).path.referenceLog last (z q).re at low
  rw [least] at value
  exact Real.exp_le_exp.mp (value ▸ low)

/-- The reference room keeps the prescribed original point and the
preceding side point. Above the preceding room they form the two
separated input values of the bounded trial.
Source: `02-flags.tex:581–634`; `04-calculus.tex:695–817`. -/
theorem WindowLiftReference.exists_trialTarget {s : ℝ} {s0 : 0 < s} {depth : RayDepth V.chart}
    {A : ControlledPacketTests F b W ι} {carried : V.Carries A} (B : WindowLiftReference depth A carried s0)
    (room : OrdinaryRoom n b) {least sep step c start : ℝ} (least0 : 0 < least) (sep0 : 0 < sep)
    (c1 : 1 ≤ c) (bound : A.commonBound ≤ c) {buffer : ℕ} (i : ι) (buffered : (A.test i).geometry.bufferPower ≤ buffer)
    {sign : Bool} {j : Fin m} {z : ℂ} (held : z ∈ usablePacketBand (A.test i) sign j)
    (up : 0 ≤ signedHeight sign z) (thin : (A.angularHeightModulus).value z.re ≤ least)
    (big : ∀ hj : 0 < j.val,
      sep * c ^ (2 * buffer + 4) * 2 ^ buffer ≤ (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re)
    (fit : complexify ((A.test i).ordinary.real_reference z.re) ∈ room.smaller)
    (cut : (A.test i).workingAnchor - W.backstep < start - step) (before : start < z.re)
    (afterAnchor : (B.family.test i).path.anchor - R.backstep ≤ start) :
    ∃ U : WindowTrialTarget (R := R) B.family room least sep step (buffer + 3),
      U.member = i ∧ U.start = start ∧ U.sign = sign ∧ U.band = j ∧ U.point.re = z.re ∧
      (z.im ≠ 0 → U.point = z) ∧
      ∀ hj : 0 < j.val, ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).upper z.re ≤ signedHeight sign z →
        U.second = sidePointBefore (A.test i) sign j hj z := by
  classical
  obtain ⟨p, re, offRay, thinP, use, positive, unchanged⟩ :=
    exists_usable_offRay_onColumn (A.test i) held up least0 ((A.angular_height_bound i sign j held.1).trans thin)
  have past : (A.test i).geometry.commonStart < z.re := by
    rw [← (A.test i).geometry.common_start sign j]
    exact held.1.1
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  let U₀ : WindowTrialTarget (R := R) B.family room least sep step (buffer + 3) := {
    member := i
    point := p
    second := p
    sign := sign
    band := j
    secondSign := sign
    secondBand := j
    start := start
    nonreal := offRay
    thin := thinP
    usable := B.usable i sign j p use positive
    upward := positive
    column := rfl
    secondThin := thinP
    secondRoom := (B.usable i sign j p use positive).1
    apart := Or.inl rfl
    realRoom := by rw [re, B.ordinary]; exact fit
    cut := by exact (B.cut i).trans_lt cut
    before := re.symm ▸ before
    afterAnchor := afterAnchor }
  by_cases earlier : ∃ hj : 0 < j.val, ((A.test i).geometry.room sign prev).upper z.re ≤ signedHeight sign z
  · obtain ⟨hj, high⟩ := earlier
    let w := sidePointBefore (A.test i) sign j hj z
    let Q := (A.test i).geometry.room sign prev
    have rw₀ : w.re = z.re := by simp [w, sidePointBefore, atHeight]
    have height : signedHeight sign w = Q.side z.re := signedHeight_atHeight _ _ _
    have oldRoom : w ∈ Q.domain := sidePointBefore_mem_room (A.test i) past hj
    have qstart : Q.start < z.re := by change ((A.test i).geometry.room sign prev).start < z.re; rwa [(A.test i).geometry.common_start]
    have sidePositive : 0 < Q.side z.re := by
      have sep := (Q.ordered _ qstart).2.1
      linarith [(Q.collar_small _ qstart).1, Q.collar_positive _ qstart, Q.side_positive _ qstart]
    have secondUsable : w ∈ usablePacketBand (A.test i) sign prev := ⟨oldRoom, by rw [height, rw₀]⟩
    have separation := sidePointBefore_apart (A.test i) hj past high buffered c1
      ((A.geometry_bound i).trans bound) sep0 (big hj)
    have pEq : p = z := unchanged (not_real_above_sidePointBefore (A.test i) hj past high)
    let target : WindowTrialTarget (R := R) B.family room least sep step (buffer + 3) :=
      { U₀ with
        second := w
        secondBand := prev
        column := rw₀.trans re.symm
        secondThin := (A.angular_height_bound i sign prev oldRoom).trans (rw₀.symm ▸ thin)
        secondRoom := (B.usable i sign prev w secondUsable (height.symm ▸ sidePositive.le)).1
        apart := Or.inr ⟨separation.1, by
          change sep * |w.im| ^ (buffer + 3) ≤ |p.im ^ 2 - w.im ^ 2|
          rw [pEq]
          exact separation.2⟩ }
    exact ⟨target, rfl, rfl, rfl, rfl, re, unchanged, fun _ _ => rfl⟩
  · exact ⟨U₀, rfl, rfl, rfl, rfl, re, unchanged, fun hj high => (earlier ⟨hj, high⟩).elim⟩

#print axioms realColumn_tendsto_of_rateGapFar
#print axioms WindowLiftReference.exists_trialTarget

end Hilbert16.CleanRoom.JointGrowth
