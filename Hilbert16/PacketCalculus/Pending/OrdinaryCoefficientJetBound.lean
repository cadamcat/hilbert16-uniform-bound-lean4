import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SeriesTail
noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

open Filter
open scoped Topology

/-- The ordinary projection, viewed as a real-linear map. -/
private def ordinaryProjectionRCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  (ordinaryProjectionCLM n k).restrictScalars ℝ

/-- The ordinary projection, as a real-linear map, sends a single
ordinary-coordinate direction to the corresponding single ordinary direction. -/
private theorem ordinaryProjectionRCLM_pi_single_castAdd {n k : ℕ} (i : Fin n) (c : ℂ) :
    ordinaryProjectionRCLM n k (Pi.single (Fin.castAdd k i) c : ComplexSpace (n + k)) =
      (Pi.single i c : ComplexSpace n) := by
  ext j
  simp only [ordinaryProjectionRCLM, ordinaryProjectionCLM,
    ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hne : Fin.castAdd k j ≠ Fin.castAdd k i := fun h => hj (Fin.castAdd_inj.mp h)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]

/-- The ordinary projection, as a real-linear map, kills a single
free-coordinate direction. -/
private theorem ordinaryProjectionRCLM_pi_single_natAdd {n k : ℕ} (i : Fin k) (c : ℂ) :
    ordinaryProjectionRCLM n k (Pi.single (Fin.natAdd n i) c : ComplexSpace (n + k)) = 0 := by
  funext j
  simp only [ordinaryProjectionRCLM, ordinaryProjectionCLM,
    ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
  have hne : Fin.castAdd k j ≠ Fin.natAdd n i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  rw [Pi.single_eq_of_ne hne]

/-- One differentiation step of a function that factors through the ordinary
projection: the new derivative still factors, with an analytic factor. A free
direction gives the zero factor, and an ordinary direction the directional
derivative of the previous factor. -/
private theorem exists_factor_step {n k : ℕ} {U : Set (ComplexSpace n)} (hU : IsOpen U)
    {F : ComplexSpace (n + k) → ℂ} {G : ComplexSpace n → ℂ} (hG : AnalyticOnNhd ℝ G U)
    (hF : ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ U → F x = G (ordinaryProjection x))
    (j : Fin (n + k)) (im : Bool) :
    ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
      ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ U →
        fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) = G' (ordinaryProjection x) := by
  have hP : ∀ y : ComplexSpace (n + k), ordinaryProjectionRCLM n k y = ordinaryProjection y :=
    fun _ => rfl
  refine Fin.addCases (motive := fun j => ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
      ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ U →
        fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) = G' (ordinaryProjection x))
    ?_ ?_ j
  · intro i
    refine ⟨fun z => fderiv ℝ G z (Pi.single i (if im then Complex.I else 1)), ?_, ?_⟩
    · have hd : AnalyticOnNhd ℝ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℂ
          (Pi.single i (if im then Complex.I else 1))).comp_analyticOnNhd hd
    · intro x hx
      have hxU : ordinaryProjection ⁻¹' U ∈ 𝓝 x :=
        (hU.preimage (ordinaryProjectionCLM n k).continuous).mem_nhds hx
      have heq : F =ᶠ[𝓝 x] fun y => G (ordinaryProjection y) :=
        Filter.eventually_of_mem hxU fun y hy => hF y hy
      have hchain : fderiv ℝ (fun y => G (ordinaryProjection y)) x =
          (fderiv ℝ G (ordinaryProjection x)).comp (ordinaryProjectionRCLM n k) := by
        have hgd : DifferentiableAt ℝ G (ordinaryProjection x) :=
          (hG (ordinaryProjection x) hx).differentiableAt
        have h1 : HasFDerivAt (fun y => G (ordinaryProjectionRCLM n k y))
            ((fderiv ℝ G (ordinaryProjectionRCLM n k x)).comp (ordinaryProjectionRCLM n k)) x :=
          hgd.hasFDerivAt.comp x (ordinaryProjectionRCLM n k).hasFDerivAt
        simpa only [hP] using h1.fderiv
      simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
        ordinaryProjectionRCLM_pi_single_castAdd]
  · intro i
    refine ⟨0, analyticOnNhd_const, ?_⟩
    intro x hx
    have hxU : ordinaryProjection ⁻¹' U ∈ 𝓝 x :=
      (hU.preimage (ordinaryProjectionCLM n k).continuous).mem_nhds hx
    have heq : F =ᶠ[𝓝 x] fun y => G (ordinaryProjection y) :=
      Filter.eventually_of_mem hxU fun y hy => hF y hy
    have hchain : fderiv ℝ (fun y => G (ordinaryProjection y)) x =
        (fderiv ℝ G (ordinaryProjection x)).comp (ordinaryProjectionRCLM n k) := by
      have hgd : DifferentiableAt ℝ G (ordinaryProjection x) :=
        (hG (ordinaryProjection x) hx).differentiableAt
      have h1 : HasFDerivAt (fun y => G (ordinaryProjectionRCLM n k y))
          ((fderiv ℝ G (ordinaryProjectionRCLM n k x)).comp (ordinaryProjectionRCLM n k)) x :=
        hgd.hasFDerivAt.comp x (ordinaryProjectionRCLM n k).hasFDerivAt
      simpa only [hP] using h1.fderiv
    simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
      ordinaryProjectionRCLM_pi_single_natAdd, map_zero, Pi.zero_apply]

/- Proof. By induction on `word` show that there is a function `G_w`
analytic on `A.domain` with `complexIndependentJet w (A.value ∘ ordinaryProjection) x =
G_w (ordinaryProjection x)` whenever `ordinaryProjection x ∈ A.domain`: for `w = []`
take `A.value`; for `(j, im) :: w` the derivative in a free slot `j = natAdd n i`
vanishes (the function is constant along it near `x`), and in an ordinary slot
`j = castAdd k i` it is the directional derivative of `G_w` along `Pi.single i`
(chain rule with the continuous linear projection; `G_w` is smooth since `A.value`
is analytic on the open `A.domain`). Then `‖G_w‖` is bounded on the compact `K`
(`IsCompact.exists_bound_of_continuousOn`). -/
/-- The independent jets of an ordinary coefficient, read on the independent
chart, are bounded wherever the ordinary projection lies in a compact subset of
the coefficient domain. -/
theorem ordinaryCoefficient_jet_bounded {n k : ℕ} {b : Space n} {c : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) {K : Set (ComplexSpace n)} (hK : IsCompact K)
    (hKA : K ⊆ A.domain) (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ K →
      ‖complexIndependentJet word (fun y => A.value (ordinaryProjection y)) x‖ ≤ M := by
  have hmain : ∀ word : List (ComplexDerivativeSlot (n + k)),
      ∃ G : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G A.domain ∧
        ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ A.domain →
          complexIndependentJet word (fun y => A.value (ordinaryProjection y)) x =
            G (ordinaryProjection x) := by
    intro word
    induction word with
    | nil => exact ⟨A.value, AnalyticOnNhd.restrictScalars (𝕜 := ℝ) A.analytic, fun x _ => rfl⟩
    | cons s rest ih =>
      obtain ⟨j, im⟩ := s
      obtain ⟨G, hG, hGj⟩ := ih
      obtain ⟨G', hG', hG'j⟩ :=
        exists_factor_step (n := n) (k := k) (U := A.domain)
          (F := fun y => complexIndependentJet rest
            (fun z => A.value (ordinaryProjection z)) y) (G := G) A.domain_open hG hGj j im
      exact ⟨G', hG', fun x hx => by
        simpa only [complexIndependentJet] using hG'j x hx⟩
  obtain ⟨G, hG, hGj⟩ := hmain word
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hG.continuousOn.mono hKA)
  exact ⟨M, fun x hx => by rw [hGj x (hKA hx)]; exact hM _ hx⟩

end Hilbert16.PacketCalculus
