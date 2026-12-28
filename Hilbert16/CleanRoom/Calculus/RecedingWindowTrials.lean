import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.RateGapLevels
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftCofinal
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowTrialPool
/-! # Receding starting columns for the bounded two-point trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {R W : PacketRequest m n k b} {ι : Type}

/-- Prescribed leads along a subsequence of one family are paid by the
distance available on its original paths. All the trials lie in the same
two-point pool. Their starting columns recede, and every common rate and
gap threshold is eventually ready on the entire backed ray.
Source: `03-separation.tex:91–112,1335–1392`; `04-calculus.tex:46–77,695–817`. -/
theorem WindowLiftReference.select_readyWindows_along {s : ℝ} {s0 : 0 < s} {depth : RayDepth V.chart}
    {A : ControlledPacketTests F b W ι} {carried : V.Carries A} (B : WindowLiftReference depth A carried s0)
    {S : FlagSequence F} (sat : Saturated S) (room : OrdinaryRoom n b)
    {least sep step c Dfix : ℝ} (least0 : 0 < least) (sep0 : 0 < sep) (step0 : 0 ≤ step)
    (c1 : 1 ≤ c) (bound : A.commonBound ≤ c) (roomFit : W.ordinary.larger ⊆ room.smaller)
    (width : s + step + 10 ≤ Dfix) {buffer : ℕ} (buffered : ∀ i, (A.test i).geometry.bufferPower ≤ buffer)
    {H : RateThreshold m} (common : CommonFar B.family H)
    (lead : ℕ → ℝ) {sign : Bool} {j : Fin m} (i : ℕ → ι) (z : ℕ → ℂ)
    (held : ∀ q, z q ∈ usablePacketBand (A.test (i q)) sign j) (up : ∀ q, 0 ≤ signedHeight sign (z q))
    (dist : ∀ r, ∀ᶠ q in atTop,
      (A.test (i q)).workingAnchor - W.backstep + (Dfix + 2 * max (lead r) 0) ≤ (z q).re)
    (far : ∀ H' : RateThreshold m, (∀ e ∈ H'.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, H'.Ready (A.test (i q)).path (z q).re)
    (extra : ℕ → Prop) (extraFar : ∀ᶠ q in atTop, extra q) :
    ∃ (ψ : ℕ → ℕ) (target : ℕ → WindowTrialTarget (R := R) B.family room least sep step (buffer + 3)),
      StrictMono ψ ∧ Tendsto (fun q => (target q).start) atTop atTop ∧
      (∀ q, let u := target q; let p := z (ψ q)
        u.member = i (ψ q) ∧ u.sign = sign ∧ u.band = j ∧ u.point.re = p.re ∧ (p.im ≠ 0 → u.point = p) ∧
        extra (ψ q) ∧ (B.family.test u.member).workingAnchor ≤ p.re ∧
        u.start + 2 < p.re ∧ u.start + 2 + lead q ≤ p.re ∧
        (∀ hj : 0 < j.val, ((A.test (i (ψ q))).geometry.room sign ⟨j.val - 1, by omega⟩).upper p.re ≤
          signedHeight sign p → u.second = sidePointBefore (A.test (i (ψ q))) sign j hj p) ∧
        ∀ t, u.start - step - 2 ≤ t → H.Ready (B.family.test u.member).path t) ∧
      ∀ H' : RateThreshold m, CommonFar B.family H' →
        ∀ᶠ q in atTop, ∀ t, (target q).start - step - 2 ≤ t → H'.Ready (B.family.test (target q).member).path t := by
  let U := WindowTrialTarget (R := R) B.family room least sep step (buffer + 3)
  let eligible (r q : ℕ) (u : U) : Prop :=
    let p := z q
    (r : ℝ) ≤ u.start ∧ u.member = i q ∧ u.sign = sign ∧ u.band = j ∧
      u.point.re = p.re ∧ (p.im ≠ 0 → u.point = p) ∧
      extra q ∧ (B.family.test u.member).workingAnchor ≤ p.re ∧
      u.start + 2 < p.re ∧ u.start + 2 + lead r ≤ p.re ∧
      (∀ hj : 0 < j.val, ((A.test (i q)).geometry.room sign ⟨j.val - 1, by omega⟩).upper p.re ≤
        signedHeight sign p → u.second = sidePointBefore (A.test (i q)) sign j hj p) ∧
      ∀ t, u.start - step - 2 ≤ t →
        H.Ready (B.family.test u.member).path t ∧ (rateGapLevel m r).Ready (B.family.test u.member).path t
  have eventuallyEligible (r : ℕ) : ∀ᶠ q in atTop, ∃ u : U, eligible r q u := by
    let level := rateGapLevel m r
    let both : RateThreshold m := ⟨H.comparisons ++ level.comparisons⟩
    have commonBoth : CommonFar B.family both := common.append (rateGapLevel_rateGap (m := m) r)
    obtain ⟨N, lag, target, startFar, targets, _⟩ := B.select_readyWindows (R := R)
      sat room least0 sep0 step0 c1 bound roomFit width buffered commonBoth (Lc := lead r)
      i z held up (dist r) far extra extraFar
    obtain ⟨M, late⟩ := eventually_atTop.mp (startFar.eventually_ge_atTop (r : ℝ))
    refine eventually_atTop.mpr ⟨M + N, fun q hq => ?_⟩
    have index : q - N + N = q := Nat.sub_add_cancel (by omega)
    have start := late (q - N) (by omega)
    obtain ⟨member, begin, signs, bands, column, point, extra, anchor, before, lead, second, ready⟩ :=
      targets (q - N)
    rw [index] at member begin column point extra anchor before lead second ready
    refine ⟨target (q - N), start, member, signs, bands, column, point, extra, anchor, before, lead, second, ?_⟩
    intro t ht
    have paid := ready t (by linarith)
    exact (RateThreshold.ready_append H level).mp paid
  obtain ⟨ψ, mono, chooseTrial⟩ := Filter.extraction_forall_of_eventually eventuallyEligible
  choose target facts using chooseTrial
  have starts : Tendsto (fun q => (target q).start) atTop atTop :=
    tendsto_atTop_mono (fun q => (facts q).1) tendsto_natCast_atTop_atTop
  refine ⟨ψ, target, mono, starts, fun q => ?_, fun H' common' => ?_⟩
  · obtain ⟨_, member, signs, bands, column, point, extra, anchor, before, lead, second, ready⟩ := facts q
    exact ⟨member, signs, bands, column, point, extra, anchor, before, lead, second, fun t ht => (ready t ht).1⟩
  · obtain ⟨L, low⟩ := H'.exists_level
    filter_upwards [eventually_ge_atTop L] with q late t ht
    refine RateThreshold.ready_of_rateGapLevel common' (L := (q : ℝ)) (fun e he => (low e he).trans ?_)
      ((facts q).2.2.2.2.2.2.2.2.2.2.2 t ht).2
    exact_mod_cast late

#print axioms WindowLiftReference.select_readyWindows_along

end Hilbert16.CleanRoom.JointGrowth
