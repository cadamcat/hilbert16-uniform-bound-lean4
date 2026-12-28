import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.HigherJetTargetTrials
import Hilbert16.CleanRoom.Calculus.JetTargetStrips
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowHigherJetTargetStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Anchor-window trials with prescribed vertical jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Targets of small height with a vertical jet up to the order `K` close to that of the Taylor polynomial of the
curve, over real points of `N`, with small heights and jets on the original anchor windows, are the complex inputs of
trials in `near` with boxes in `room`, with this vertical jet. Source: `04-calculus.tex:46–77,663–709,729–786,795–855,927–939`. -/
def WindowHigherJetTrials (D : PacketCore Tag F n b) (near room : Set (ComplexSpace n)) (N : Set (Space n)) : Prop :=
  ∀ (order keep K : ℕ), order ≤ keep + 1 → ∀ M E : ℝ, 0 < M → 0 ≤ E →
      ∃ least : ℝ, 0 < least ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι) (κ : Type) (T : TargetData D order (higherOrder keep K) M E N A κ),
        T.Slow → (∀ a, |(T.point a).im| ≤ least) → ∀ d : κ → ℕ → ComplexSpace n,
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d a k j - realJet k (realTaylor (higherOrder keep K)
          (fun t => (T.curve a t j : ℂ)) (T.point a).re) (T.point a).im‖ ≤
            E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        ∃ X : WindowFrameTrials D near order (A.reindex T.member), X.box ⊆ room ∧ X.sign = T.sign ∧ X.band = T.band ∧
          X.point = T.point ∧ (∀ a, X.input a = Fin.append (T.target a)
            fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l)) ∧
          (∀ a, X.tests.reference a (T.point a).re = T.curve a (T.point a).re) ∧
          (∀ a k, 0 < k → k ≤ K → ∀ j,
            realJet k (fun w : ℝ => X.tests.value a (((T.point a).re : ℂ) + Complex.I * w) j) (T.point a).im =
              d a k j) ∧ (∀ a, X.point a ∈ interpolationStrip X.tests.width) ∧ X.start = T.lower

/-- Targets of small height with a vertical jet up to the order `K` close to that of the Taylor polynomial of the
curve, over the real points of one sixth of a ball inside the room, are the complex inputs of trials, with this vertical
jet. Source: `04-calculus.tex:46–77,663–709,729–786,795–855,927–939`. -/
theorem exists_windowHigherJetTargetTrials_ball (D : PacketCore Tag F n b) {near room : Set (ComplexSpace n)} {R : ℝ}
    (R0 : 0 < R) (inBall : ball (Blueprint.complexify b) R ⊆
      near ∩ (room ∩ {x : ComplexSpace n | (fun j => (x j).re) ∈ D.ordinaryDomain})) :
    WindowHigherJetTrials D near room (Blueprint.complexify ⁻¹' ball (Blueprint.complexify b) (R / 2 / 3)) := by
  classical
  obtain ⟨box, compact, fit, strips⟩ := exists_windowHigherJetTargetStrips_ball b R0 inBall
  refine fun order keep K orders M E M0 E0 => ?_
  obtain ⟨back, least, back0, least0, serve⟩ := strips keep K M E M0 E0
  refine ⟨least, least0, fun {n₁ b₁ R₁ ι} A κ T slow low d close => ?_⟩
  let v (a : κ) (e : ℕ) : Space n := fun j => iteratedDeriv e (fun t => T.curve a t j) (T.point a).re
  have read (a : κ) (e : ℕ) (j : Fin n) :
      realJet e (fun t => (T.curve a t j : ℂ)) (T.point a).re = (v a e j : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e _) (T.point a).re
  have nonreal (a : κ) : (T.point a).im ≠ 0 := by
    intro zero
    have h := T.upward a
    rw [signedHeight, zero, mul_zero] at h
    exact lt_irrefl _ h
  have start (a : κ) : v a 0 = T.curve a (T.point a).re := by
    funext j
    simp only [v, iteratedDeriv_zero]
  have sizes {a : κ} {c : ℝ} (c0 : 0 ≤ c) {e : ℕ}
      (h : ∀ j, |iteratedDeriv e (fun t => T.curve a t j) (T.point a).re| ≤ c) : ‖v a e‖ ≤ c :=
    (pi_norm_le_iff_of_nonneg c0).mpr fun j => h j
  have taylor (a : κ) (j : Fin n) : realTaylor (higherOrder keep K) (fun t => (T.curve a t j : ℂ)) (T.point a).re =
      jetLine (higherOrder keep K) (v a) j :=
    realTaylor_eq_jetLine fun e _ => read a e j
  have hPk : keep + 1 ≤ higherOrder keep K := by
    unfold higherOrder higherPower
    nlinarith
  obtain ⟨O₀, range, target, jets, vertical, _, flat, _⟩ := serve κ T.point v T.target d nonreal low
    (fun a => by rw [start]; exact T.value a) (fun a e positive le => sizes M0.le (T.jets a e positive le))
    (fun a => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      have h := T.error a j
      unfold realTaylor at h
      simpa only [read, Pi.sub_apply] using h)
    (fun a k k0 hk j => by rw [← taylor]; exact close a k k0 hk j)
  let O := O₀.withStart T.lower
  have slowO : O.SlowAbout (fun a => (A.test (T.member a)).path.anchor) T.lower := by
    exact flat _ (fun L => by
      obtain ⟨μ, hμ⟩ := slow L
      refine ⟨μ, fun a close => ?_⟩
      obtain ⟨height, jets⟩ := hμ a close
      exact ⟨height, fun e positive le => sizes (μ.nonnegative _) (jets e positive le)⟩) T.lower
  have past (a : κ) : (A.test (T.member a)).workingAnchor - R₁.backstep < (T.point a).re := (T.after a).trans_lt (T.before a)
  have chart (a : κ) (t : ℝ) : O.reference a t ∈ D.ordinaryDomain := by
    have h := (fit (range a (O.onStrip t))).2.2
    change (fun j => (O.value a t j).re) ∈ D.ordinaryDomain at h
    rw [O.real_value a t] at h
    simpa only [Complex.ofReal_re] using h
  have roomAt (a : κ) (t : ℝ) (late : T.lower a < t) :
      freePathInput (A.test (T.member a)).path (O.reference a) t ∈ D.realDomain := by
    refine (D.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [freePathInput, Fin.append_left] using chart a t
    · simpa only [freePathInput, Fin.append_right] using T.ray a t late
  let X : WindowFrameTrials D near order (A.reindex T.member) := {
    tests := O
    box := box
    box_compact := compact
    box_near := fit.trans inter_subset_left
    range := range
    sign := T.sign
    band := T.band
    point := T.point
    usable := T.usable
    upward := fun a => (T.upward a).le
    start := T.lower
    start_before := T.before
    start_after := T.after
    tests_started := fun a => le_rfl
    slow := slowO
    real_room := fun a t late => roomAt a t late
    background_jets := fun a l e he => by
      let Q := A.test (T.member a)
      have ref : ContDiffAt ℝ order (O.reference a) (T.point a).re := O.reference_contDiffAt a order _
      have own : ContDiffAt ℝ order (T.curve a) (T.point a).re := (T.smooth a).of_le (by exact_mod_cast le_top)
      have curves (d : ℕ) (hd : d ≤ order) (j : Fin (n + k)) :
          realJet d (fun t => (freePathInput Q.path (O.reference a) t j : ℂ)) (T.point a).re =
            realJet d (fun t => (freePathInput Q.path (T.curve a) t j : ℂ)) (T.point a).re := by
        refine Fin.addCases (fun e => ?_) (fun e => ?_) j
        · simp only [freePathInput, Fin.append_left]
          exact (jets a d (hd.trans orders) e).trans (read a d e).symm
        · simp only [freePathInput, Fin.append_right]
      let L : Space m →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
      have outer : ContDiffAt ℝ order (fun x => L (D.realBackgroundFunction x))
          (freePathInput Q.path (O.reference a) (T.point a).re) :=
        L.contDiff.comp_contDiffAt _ (D.realBackground_analytic _ (roomAt a _ (T.before a))).contDiffAt
      have compare := realJet_comp_eq (freePathInput_contDiffAt Q D.firstBand D.firstBand_zero (past a) ref)
        (freePathInput_contDiffAt Q D.firstBand D.firstBand_zero (past a) own) outer curves e he
      exact compare.trans (T.background a l e he) }
  refine ⟨X, fun x hx => (fit hx).2.1, rfl, rfl, rfl, fun a => ?_, fun a => ?_, vertical, fun a => (target a).1, rfl⟩
  · change Fin.append (O₀.value a (T.point a)) _ = _
    rw [(target a).2]
    rfl
  · funext j
    have h := jets a 0 (Nat.zero_le _) j
    change ((O.reference a (T.point a).re j : ℝ) : ℂ) = _ at h
    rw [Complex.ofReal_inj] at h
    rw [h, start]

/-- Targets of small height with a vertical jet up to the order `K` close to that of the Taylor polynomial of the
curve are the complex inputs of trials, with this vertical jet.
Source: `04-calculus.tex:46–77,663–709,729–786,795–855,927–939`. -/
theorem exists_windowHigherJetTargetTrials (D : PacketCore Tag F n b) {near room : Set (ComplexSpace n)} (openNear : IsOpen near)
    (inNear : Blueprint.complexify b ∈ near) (openRoom : IsOpen room) (inRoom : Blueprint.complexify b ∈ room) :
    ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧ WindowHigherJetTrials D near room N := by
  -- the box lies over real points of the ordinary room of the chart
  let real : Set (ComplexSpace n) := {x | (fun j => (x j).re) ∈ D.ordinaryDomain}
  have openReal : IsOpen real := D.ordinaryDomain_open.preimage
    (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  obtain ⟨R, R0, inBall⟩ := Metric.isOpen_iff.mp (openNear.inter (openRoom.inter openReal)) _
    ⟨inNear, inRoom, D.ordinary_contains⟩
  have continuous : Continuous (Blueprint.complexify : Space n → ComplexSpace n) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  exact ⟨_, isOpen_ball.preimage continuous, mem_ball_self (by positivity), exists_windowHigherJetTargetTrials_ball D R0 inBall⟩

#print axioms exists_windowHigherJetTargetTrials_ball
#print axioms exists_windowHigherJetTargetTrials

end Hilbert16.CleanRoom
