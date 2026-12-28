import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Filter Hilbert16.Blueprint
open scoped Topology

private theorem exists_pos_le_forall (f : ℕ → ℝ) (hf : ∀ a, 0 < f a) :
    ∀ (N : ℕ) (c₀ : ℝ), 0 < c₀ → (∀ a, N ≤ a → c₀ ≤ f a) →
      ∃ c : ℝ, 0 < c ∧ ∀ a, c ≤ f a
  | 0, c₀, hc₀, hN => ⟨c₀, hc₀, fun a => hN a (Nat.zero_le a)⟩
  | N + 1, c₀, hc₀, hN =>
    exists_pos_le_forall f hf N (min c₀ (f N)) (lt_min hc₀ (hf N)) fun a ha => by
      rcases eq_or_lt_of_le ha with heq | hlt
      · rw [← heq]
        exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hN a (Nat.succ_le_of_lt hlt))

private theorem smallest_rate_eq_exp {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) {u : ℝ} (hu : P.start < u) :
    P.rate P.smallestNode u = Real.exp u := by
  have heq : P.referenceLog P.smallestNode =ᶠ[𝓝 u] Real.exp := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact P.smallest_log v hv
  simpa only [FreePath.rate, Real.deriv_exp] using heq.deriv_eq

private theorem atHeight_true_re (u v : ℝ) : (atHeight true u v).re = u := by
  simp [atHeight, lateralSign]

private theorem atHeight_true_im (u v : ℝ) : (atHeight true u v).im = v := by
  simp [atHeight, lateralSign]

private theorem signedHeight_atHeight_true (u v : ℝ) :
    signedHeight true (atHeight true u v) = v := by
  simp [signedHeight, atHeight, lateralSign]

private theorem good_atHeight_mem_domain (B : BandRoom true) {u : ℝ} (hu : B.start < u) :
    atHeight true u (B.good u) ∈ B.domain := by
  have hc := B.collar_positive u hu
  have hs := B.side_positive u hu
  obtain ⟨hlow, hmid, hup⟩ := B.ordered u hu
  refine ⟨?_, ?_, ?_⟩
  · rw [atHeight_true_re]
    exact hu
  · rw [atHeight_true_re, signedHeight_atHeight_true]
    linarith
  · rw [atHeight_true_re, signedHeight_atHeight_true]
    linarith

/-- A controlled receding family forces an exponentially scaled lower bound
on every positive strip width containing its rooms.
Source: 02-flags.tex:288–295,581–634; 04-calculus.tex:46–77. -/
theorem angularRoomStripWidths_exp_lower {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ) (angular : UniformFamilyControls A)
    (anchors_far : Tendsto (fun a => (A.test a).workingAnchor) atTop atTop)
    (width : ℕ → ℝ) (width_positive : ∀ a, 0 < width a)
    (room_width : ∀ a sign j z, z ∈ ((A.test a).geometry.room sign j).domain →
      |z.im| < width a) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, c ≤ width a * Real.exp (A.test a).workingAnchor := by
  let j₀ : Fin m := (A.test 0).path.smallestNode
  have hexp_ev : ∀ᶠ a in atTop,
      2 * angular.epsilon j₀ ≤ Real.exp (A.test a).workingAnchor :=
    (Real.tendsto_exp_atTop.comp anchors_far).eventually_ge_atTop (2 * angular.epsilon j₀)
  have herr_ev : ∀ᶠ a in atTop,
      A.geometry_error.value (A.test a).workingAnchor ≤ 1 :=
    (A.geometry_error.tends_zero.comp anchors_far).eventually (ge_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hexp_ev.and herr_ev)
  refine exists_pos_le_forall
    (fun a => width a * Real.exp (A.test a).workingAnchor)
    (fun a => mul_pos (width_positive a) (Real.exp_pos _))
    N (Real.pi / 6) (div_pos Real.pi_pos (by norm_num)) ?_
  intro a ha
  obtain ⟨hexp, herr⟩ := hN a ha
  let T := A.test a
  let P := T.path
  let G := T.geometry
  let j : Fin m := P.smallestNode
  let u : ℝ := T.workingAnchor
  have hj : j = j₀ := by
    apply Fin.ext
    have h1 := P.smallest_last
    have h0 := (A.test 0).path.smallest_last
    omega
  have hstart : (G.room true j).start < u := by
    rw [G.common_start true j]
    exact T.commonStart_lt_workingAnchor
  have hpstart : P.start < u := by
    have hc : G.commonStart < u := by rwa [G.common_start true j] at hstart
    exact lt_of_le_of_lt G.path_start hc
  have hrate : P.rate j u = Real.exp u := smallest_rate_eq_exp P hpstart
  set h := (G.room true j).good u
  have hh_pos : 0 < h := ((G.room true j).collar_small u hstart).1
  set z := atHeight true u h
  have hz_dom : z ∈ (G.room true j).domain := good_atHeight_mem_domain (G.room true j) hstart
  have hh_lt : h < width a := by
    have hw := room_width a true j z hz_dom
    rwa [atHeight_true_im, abs_of_pos hh_pos] at hw
  set θ := ((G.determination true j).logarithm j z).im
  have hphase := G.good_phase true j u hstart
  change 0 < lateralSign true * θ ∧ lateralSign true * θ < Real.pi / 2 at hphase
  rw [show lateralSign true = 1 from rfl, one_mul] at hphase
  have hθ_pos : 0 < θ := hphase.1
  have hθ_lt : θ < Real.pi / 2 := hphase.2
  have hcos : Real.cos θ = angular.epsilon j₀ / Real.exp u := by
    have heq := G.good_equation true j u hstart
    change Real.cos θ = G.epsilon j / P.rate j u at heq
    rw [heq, hrate, angular.epsilon_fixed a j, hj]
  have hcos_le : Real.cos θ ≤ 1 / 2 := by
    rw [hcos, div_le_div_iff₀ (Real.exp_pos u) two_pos]
    linarith
  have hθ_ge : Real.pi / 3 ≤ θ := by
    by_contra hlt'
    have hlt : θ < Real.pi / 3 := lt_of_not_ge hlt'
    have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
    have hpi3_mem : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hstrict := Real.strictAntiOn_cos hθ_mem hpi3_mem hlt
    rw [Real.cos_pi_div_three] at hstrict
    linarith
  have hang := G.angular_imaginary true j j z le_rfl hz_dom
  change |θ - z.im * P.rate j z.re| ≤ G.error.value z.re * |z.im| * P.rate j z.re at hang
  rw [atHeight_true_re, atHeight_true_im, abs_of_pos hh_pos, hrate] at hang
  have hsub : θ - h * Real.exp u ≤ G.error.value u * h * Real.exp u :=
    (abs_le.mp hang).2
  have herr_u : G.error.value u ≤ 1 :=
    le_trans (A.geometry_error_bound a u (sub_le_self _ R.backstep_nonnegative)) herr
  have hprod_pos : 0 < h * Real.exp u := mul_pos hh_pos (Real.exp_pos u)
  have herr_mul : G.error.value u * (h * Real.exp u) ≤ 1 * (h * Real.exp u) :=
    mul_le_mul_of_nonneg_right herr_u hprod_pos.le
  have hθ_le_two : θ ≤ 2 * (h * Real.exp u) := by
    linarith [hsub, herr_mul,
      show G.error.value u * h * Real.exp u = G.error.value u * (h * Real.exp u) by ring]
  have hw_lt : h * Real.exp u < width a * Real.exp u :=
    mul_lt_mul_of_pos_right hh_lt (Real.exp_pos u)
  linarith

end Hilbert16.OrdinaryPacketPackages
