import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.HigherTaylorControl
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.PrescribedFamily
import Hilbert16.CleanRoom.Calculus.ProvisionalMember
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.RequestRooms.AngularRooms
/-! # The provisional family

The provisional tests over the members of a tuned family, at far columns and over strip tests which are slow about
the anchors, form one controlled family in angular rooms, with the Taylor control of the request. Its backgrounds
are the Taylor polynomials of the real backgrounds of the curves.
Source: `02-flags.tex:289–364,581–697,729–835`; `03-separation.tex:114–147`; `04-calculus.tex:46–77,705–786,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {b₁ : Space n₁}
  {C₀ : PacketCore Tag F n₀ b₀} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}

/-- The provisional tests over far columns of a tuned family form one controlled family in angular rooms.
Source: `02-flags.tex:289–364,581–697,729–835`; `04-calculus.tex:46–77,705–786,795–855`. -/
theorem controlledFamily_provisionalFamily (anchors : PacketRegimeWitness C₀)
    (A : ControlledPacketTests F b₁ R₁ ι) (R : PacketRequest m n k b)
    (second : 2 ≤ R₁.jetOrder) (tuned : ∀ a, TunedFreeRules (A.test a).path)
    {N : ℕ} (one : 1 ≤ N) (orders : max N 2 ≤ R₁.jetOrder + R₁.taylorOrder) (deep : R.jetOrder + R.taylorOrder ≤ N)
    {M e : ℝ} (hM : 0 < M) (e0 : 0 ≤ e)
    {weight least basePower p₂ p₁ : ℝ} {join : Fin m → ℝ}
    (weightLarge : 2 ≤ weight) (requested : R.minimumSideWeight ≤ weight)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ weight)
    (baseLower : 2 ≤ basePower) (lower₂ : basePower < p₂) (lower₁ : p₂ < p₁) (top : p₁ ≤ 4)
    (least0 : 0 < least) (leastSmall : least ≤ 1 / 2)
    (joins : ∀ j, least ≤ join j ∧ 16 * join j * least ≤ 1) (ceiling : ∀ j, 4 * join j ≤ R.maximumJoinEpsilon j)
    {width : ℝ} (positive : 0 < width) :
    ∃ (H : RateThreshold m) (c : ContourSettings m) (error : VanishingModulus) (thin : ℝ),
      CommonFar A H ∧ c.weight = weight ∧ c.power = basePower ∧ c.join = join ∧ c.least = least ∧
      0 < thin ∧ thin ≤ 1 ∧ thin ≤ width / 2 ∧
      ∀ (κ : Type) (member : κ → ι) (time lower : κ → ℝ) (g : κ → ℝ → Space m) (smooth : ∀ a, ContDiff ℝ ∞ (g a))
        (O : StripTests n b κ), O.width = width →
        (∀ a, MapsTo (O.value a) (interpolationStrip width) R.ordinary.larger) → (∀ a, O.start a ≤ lower a) →
        O.SlowAbout (fun a => (A.test (member a)).path.anchor) lower →
        (∀ a, H.Ready (A.test (member a)).path (time a)) → (∀ a, lower a < time a) →
        (∀ a, (A.test (member a)).workingAnchor - R₁.backstep ≤ lower a) →
        (∀ a, (A.test (member a)).path.anchor - R.backstep ≤ lower a) →
        (∀ a t, lower a < t → ∀ l r, r ≤ N + 1 → |iteratedDeriv r (fun u => g a u l) t| ≤ M) →
        ∃ (P : ∀ a, ProvisionalMember c R (A.test (member a)).path (A.free_rules (member a)) (O.test R.jetOrder a)
            (g a) (smooth a) N e M p₂ p₁ thin error (lower a) (time a))
          (B : ControlledPacketTests F b R κ), B.test = (fun a => (P a).test) ∧ B.InAngularRooms ∧
          Nonempty (OrdinaryTaylorControl B R.taylorOrder) := by
  classical
  obtain ⟨H, c, error, thin, common, cWeight, cPower, cJoin, cLeast, thin0, thinOne, thinHalf, serve⟩ :=
    controlledFamily_provisionalMembers anchors A R second tuned one orders deep hM e0 weightLarge requested
      dominance baseLower lower₂ lower₁ top least0 leastSmall joins ceiling positive
  refine ⟨H, c, error, thin, common, cWeight, cPower, cJoin, cLeast, thin0, thinOne, thinHalf,
    fun κ member time lower g smooth O same range started slow ready before after early jets => ?_⟩
  subst same
  let P := fun a => Classical.choice (serve (member a) (time a) (lower a) (g a) (smooth a) (O.test R.jetOrder a)
    (ready a) (before a) (after a) (early a) (jets a) (O.test_domain _ a) (by rw [O.test_value]; exact range a)
    ((O.test_start _ a).le.trans (started a)))
  let T := fun a => (P a).test
  have cut (a : κ) : lower a ≤ (T a).workingAnchor - R.backstep := by
    change lower a ≤ (P a).wide.commonStart + R.backstep - R.backstep
    rw [add_sub_cancel_right]
    exact ((P a).lower_lt.trans (P a).start_lt).le
  have taylorLe : R.taylorOrder ≤ N := by omega
  have jetBound (a : κ) (l : Fin m) (h : ℕ) (small : h ≤ N + 1) (u : ℝ) (past : lower a < u) :
      ‖realJet h (fun t => (g a t l : ℂ)) u‖ ≤ M := by
    rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal h (fun t => g a t l)) u, Complex.norm_real, Real.norm_eq_abs]
    exact jets a u past l h small
  have smoothL (a : κ) (l : Fin m) : ContDiff ℝ (⊤ : ℕ∞) (fun t => (g a t l : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_pi.mp (smooth a) l).of_le (by simp))
  let back : κ → Bool → Fin m → Fin m → ControlledBackground R.taylorOrder := fun a _ _ l =>
    ControlledBackground.ofHigherTaylor taylorLe (fun t => (g a t l : ℂ)) (smoothL a l) (lower a) M hM
      (fun h small u past => jetBound a l h small u past)
  obtain ⟨B, tests, _, taylor⟩ := exists_stripFamily (R := R) O T (fun a => rfl)
    (by
      have later := slow.later fun a => cut a
      exact later)
    (fun a sign j z hz => ((P a).thin_rooms sign j z (((P a).cut_rooms sign j).2 hz)).trans_le thinHalf)
    (rateGapThreshold A) (fun _ h => (rateGapThreshold_shape A h).1)
    (fun _ h => rateGapThreshold_complete A h)
    (fun a => A.anchor_floor (member a))
    (fun a => (curvePath_tuned (old := (A.test (member a)).path) (rules := A.free_rules (member a)) (g := g a)
      (smooth := smooth a) (tuned (member a))).follows)
    (capControl_of_free A.cap_control T member (fun a l =>
      FreePath.withReferenceBackground_log_eq (FreePath.entireContinuation (A.test (member a)).path
        (A.free_rules (member a))) (g a) (smooth a) (mem_range_self l)) fun a => (after a).trans (cut a))
    (constant := c.constant + 4 + 100) (bound := ((N - R.taylorOrder + 1 : ℕ) : ℝ) * M) (by positivity)
    (power := c.polylog) (buffer := 8) error
    (fun a => ⟨(P a).cut_constant.le, (P a).cut_polylog.le, (P a).cut_buffer.le, fun u _ => by
      change (P a).cut.error.value u ≤ _
      rw [(P a).cut_error]⟩)
    back
    (fun a sign j l => ⟨le_rfl, fun u => rfl, fun z hz => by
      have wideRoom := ((P a).cut_rooms sign j).2 hz
      have started : (P a).wide.commonStart < z.re := by
        have h := wideRoom.1
        rwa [(P a).wide.common_start] at h
      have thinZ := (P a).thin_rooms sign j z wideRoom
      refine ⟨⟨((P a).lower_lt.trans ((P a).start_lt.trans started)), thinZ.trans_le thinOne⟩, ?_⟩
      change realTaylor N (fun t => (g a t l : ℂ)) z.re z.im = ((P a).cut.determination sign j).background z l
      rw [(P a).cut_determination, (P a).wide_determination]
      rfl⟩)
  refine ⟨P, B, tests, ⟨⟨c.weight, fun j => 4 * c.join j⟩,
    by change R.minimumSideWeight ≤ c.weight; rw [cWeight]; exact requested, fun a => ?_⟩, taylor⟩
  have hb : B.test a = (P a).test := congrFun tests a
  rw [hb]
  have startCut (sign : Bool) (j : Fin m) {u : ℝ} (hu : ((P a).test.geometry.room sign j).start < u) :
      (P a).cut.commonStart < u := by
    have h := hu
    change ((P a).cut.room sign j).start < u at h
    rwa [(P a).cut.common_start] at h
  refine ⟨fun j => by change (P a).cut.epsilon j = _; rw [(P a).cut_join], (P a).cut_weight,
    fun sign j u hu => (P a).cut_angular sign j u (startCut sign j hu), ?_,
    fun sign j zero u hu => (P a).cut_first sign j zero u (startCut sign j hu)⟩
  change (P a).cut.sidePower + 2 ≤ ((P a).cut.bufferPower : ℝ)
  rw [(P a).cut_power, (P a).cut_buffer]
  push_cast
  linarith

end Hilbert16.CleanRoom
