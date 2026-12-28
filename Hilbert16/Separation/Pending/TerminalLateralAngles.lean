import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.GoodPhase
/-!
# Lateral angles of the last logarithm

At the last good contour of either side the last free logarithm has angle within any fixed
slack of `±π/2` near a far anchor: its cosine is `ε_p / Λ_p`, with a common `ε_p` and the
last rate `Λ_p(u) = e^u` on every path.
Source: 03-separation.tex:1178–1186; 02-flags.tex:581–597.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

/-- For each angular slack, eventually the last free logarithm is within that slack of
`±π/2` on the two last good contours near the anchor.
Source: 03-separation.tex:1178–1186; 02-flags.tex:581–597. -/
theorem terminalFamily_lateral_angles (A : ControlledTerminalFamily V p ell a last) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop, ∀ sign u, |u - A.anchor q| ≤ 1 →
      |(A.coordinate q
        (atHeight sign u (((A.isolated q).narrowing.geometry.room sign p).good u))).im -
          lateralSign sign * (Real.pi / 2)| ≤ δ := by
  intro δ hδ
  set δ₀ := min δ (Real.pi / 4) with hδ₀_def
  have hδ0_pos : 0 < δ₀ := lt_min hδ (by linarith [Real.pi_pos])
  have hδ0_lt : δ₀ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hδ0_le_δ : δ₀ ≤ δ := min_le_left _ _
  have hsin_δ0_pos : 0 < Real.sin δ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0_pos (by linarith [hδ0_lt, Real.pi_pos])
  have he_pos : 0 < A.epsilon p := A.epsilon_positive p
  have hdiv_pos : 0 < A.epsilon p / Real.sin δ₀ := div_pos he_pos hsin_δ0_pos
  set C := Real.log (A.epsilon p / Real.sin δ₀) + 1 with hC_def
  have hq_far : ∀ᶠ q in atTop, C ≤ A.anchor q := A.anchors_far.eventually (eventually_ge_atTop C)
  filter_upwards [hq_far] with q hq sign u hu_slack
  let I := A.isolated q
  let G := I.narrowing.geometry
  let P := I.next.test.path
  let w := atHeight sign u ((G.room sign p).good u)
  have hanchor_le_u : A.anchor q - 1 ≤ u := by
    have := (abs_le.mp hu_slack).1
    linarith
  have hleft_lt_anchor : I.left < A.left q := A.left_after q
  have hwindow : A.left q + 2 ≤ A.anchor q := A.window_room q
  have hI_left_lt_u : I.left < u := by linarith
  have hray : (u : ℂ) ∈ terminalCoupledDomain G true p := I.ray_covered true u hI_left_lt_u
  have hcoupled : (u : ℂ) ∈ coupledDomain G true p := hray.1
  obtain ⟨j, _, hj_dom, _⟩ := hcoupled
  have hstart_lt : (G.room true j).start < u := by
    have := hj_dom.1
    rwa [Complex.ofReal_re] at this
  have hcommon_lt_u : G.commonStart < u := by
    rwa [G.common_start true j] at hstart_lt
  have hroom_start : (G.room sign p).start < u := by
    rwa [G.common_start sign p]
  have hw_room : w ∈ (G.room sign p).domain := good_height_mem_band (G.room sign p) hroom_start
  have hw_det : w ∈ (G.determination sign p).domain := G.domain_inside sign p hw_room
  have hfree := (G.determination sign p).free_identity w hw_det I.lastFree
  have hlast_free := I.last_free
  rw [hlast_free] at hfree
  have hcoord_eq : A.coordinate q w = (G.determination sign p).logarithm p w := by
    dsimp only [ControlledTerminalFamily.coordinate]
    exact hfree.symm
  have hsmallest_val : P.smallestNode.val + 1 = m := P.smallest_last
  have hlast_val : p.val + 1 = m := last
  have hnode_eq : P.smallestNode = p := by
    ext
    omega
  have hP_start_le : P.start ≤ G.commonStart := G.path_start
  have hP_start_lt_u : P.start < u := lt_of_le_of_lt hP_start_le hcommon_lt_u
  have hrate_exp : P.rate p u = Real.exp u := by
    unfold FreePath.rate
    have h : P.referenceLog p =ᶠ[𝓝 u] Real.exp := by
      rw [← hnode_eq]
      exact Filter.eventually_of_mem (Ioi_mem_nhds hP_start_lt_u) (fun v hv => P.smallest_log v hv)
    rw [h.deriv_eq, Real.deriv_exp]
  set Im := (A.coordinate q w).im with hIm_def
  set θ := lateralSign sign * Im with hθ_def
  have hIm_eq : Im = ((G.determination sign p).logarithm p (atHeight sign u ((G.room sign p).good u))).im := by
    simp only [hIm_def, hcoord_eq, w]
  have hθ_eq : θ = lateralSign sign * ((G.determination sign p).logarithm p (atHeight sign u ((G.room sign p).good u))).im := by
    simp only [hθ_def, hIm_eq]
  have hphase := G.good_phase sign p u hroom_start
  have hθ_pos : 0 < θ := by rw [hθ_eq]; exact hphase.1
  have hθ_lt_pi2 : θ < Real.pi / 2 := by rw [hθ_eq]; exact hphase.2
  have hcos_θ : Real.cos θ = Real.cos Im := by
    cases sign
    · simp only [hθ_def, lateralSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, Real.cos_neg]
    · simp only [hθ_def, lateralSign, ↓reduceIte, one_mul]
  have hgood_eq := G.good_equation sign p u hroom_start
  have hcos_Im : Real.cos Im = G.epsilon p / P.rate p u := by
    simpa only [hIm_eq] using hgood_eq
  have hepsilon_eq : G.epsilon p = A.epsilon p := A.epsilon_fixed q p
  rw [hepsilon_eq, hrate_exp] at hcos_Im
  rw [hcos_Im] at hcos_θ
  have hexp_le : Real.exp (A.anchor q - 1) ≤ Real.exp u := Real.exp_le_exp.mpr hanchor_le_u
  have hcos_le_anchor : Real.cos θ ≤ A.epsilon p / Real.exp (A.anchor q - 1) := by
    rw [hcos_θ]
    exact div_le_div_of_nonneg_left he_pos.le (Real.exp_pos _) hexp_le
  have hC_le : Real.log (A.epsilon p / Real.sin δ₀) ≤ A.anchor q - 1 := by
    linarith [hq]
  have hexp_C : Real.exp (Real.log (A.epsilon p / Real.sin δ₀)) ≤ Real.exp (A.anchor q - 1) :=
    Real.exp_le_exp.mpr hC_le
  have hlog_cancel : Real.exp (Real.log (A.epsilon p / Real.sin δ₀)) = A.epsilon p / Real.sin δ₀ :=
    Real.exp_log hdiv_pos
  rw [hlog_cancel] at hexp_C
  have hanchor_le_sin : A.epsilon p / Real.exp (A.anchor q - 1) ≤ Real.sin δ₀ := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hsin_δ0_pos] at hexp_C
    linarith
  have hcos_le_sin : Real.cos θ ≤ Real.sin δ₀ := hcos_le_anchor.trans hanchor_le_sin
  have hsin_sub : Real.sin (Real.pi / 2 - θ) = Real.cos θ := Real.sin_pi_div_two_sub θ
  have hsin_le : Real.sin (Real.pi / 2 - θ) ≤ Real.sin δ₀ := by
    rwa [hsin_sub]
  have hmem1 : Real.pi / 2 - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hθ_pos, hθ_lt_pi2, Real.pi_pos]
  have hmem2 : δ₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hδ0_pos, hδ0_lt, Real.pi_pos]
  have hsub_le_δ0 : Real.pi / 2 - θ ≤ δ₀ :=
    (Real.strictMonoOn_sin.le_iff_le hmem1 hmem2).mp hsin_le
  have hdiff_pos : 0 < Real.pi / 2 - θ := by linarith
  have habs_diff : |θ - Real.pi / 2| = Real.pi / 2 - θ := by
    rw [abs_sub_comm, abs_of_pos hdiff_pos]
  have habs_le_δ0 : |θ - Real.pi / 2| ≤ δ₀ := by
    rw [habs_diff]
    exact hsub_le_δ0
  have habs_le_δ : |θ - Real.pi / 2| ≤ δ := habs_le_δ0.trans hδ0_le_δ
  have hsign_eq : |Im - lateralSign sign * (Real.pi / 2)| = |θ - Real.pi / 2| := by
    cases sign
    · simp only [hθ_def, lateralSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
      have : -Im - Real.pi / 2 = -(Im + Real.pi / 2) := by ring
      rw [this, abs_neg]
    · simp only [hθ_def, lateralSign, ↓reduceIte, one_mul]
  rw [hsign_eq]
  exact habs_le_δ

end Hilbert16.Separation

