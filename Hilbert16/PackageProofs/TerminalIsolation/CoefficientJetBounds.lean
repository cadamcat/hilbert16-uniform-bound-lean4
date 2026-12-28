import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
/-!
# Finite coefficient jet bounds on a common compact room

Source: 03-separation.tex:1065–1116,1226–1238; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem terminalCoefficient_exists_factor_step {n k : ℕ}
    {U : Set (ComplexSpace n)} (hU : IsOpen U)
    {F : ComplexSpace (n + k) → ℂ} {G : ComplexSpace n → ℂ}
    (hG : AnalyticOnNhd ℝ G U)
    (hF : ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ U →
      F x = G (terminalOrdinaryProjection x))
    (j : Fin (n + k)) (im : Bool) :
    ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
      ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ U →
        fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) =
          G' (terminalOrdinaryProjection x) := by
  have hP : ∀ y : ComplexSpace (n + k),
      terminalOrdinaryProjectionRCLM n k y = terminalOrdinaryProjection y :=
    terminalOrdinaryProjectionRCLM_apply
  refine Fin.addCases (motive := fun j =>
      ∃ G' : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G' U ∧
        ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ U →
          fderiv ℝ F x (Pi.single j (if im then Complex.I else 1)) =
            G' (terminalOrdinaryProjection x)) ?_ ?_ j
  · intro i
    refine ⟨fun z => fderiv ℝ G z (Pi.single i (if im then Complex.I else 1)), ?_, ?_⟩
    · have hd : AnalyticOnNhd ℝ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℂ
          (Pi.single i (if im then Complex.I else 1))).comp_analyticOnNhd hd
    · intro x hx
      have hxU : terminalOrdinaryProjection ⁻¹' U ∈ 𝓝 x :=
        (hU.preimage (terminalOrdinaryProjectionRCLM n k).continuous).mem_nhds hx
      have heq : F =ᶠ[𝓝 x]
          fun y => G (terminalOrdinaryProjection y) :=
        Filter.eventually_of_mem hxU fun y hy => hF y hy
      have hchain : fderiv ℝ (fun y => G (terminalOrdinaryProjection y)) x =
          (fderiv ℝ G (terminalOrdinaryProjection x)).comp
            (terminalOrdinaryProjectionRCLM n k) := by
        have hgd : DifferentiableAt ℝ G (terminalOrdinaryProjection x) :=
          (hG (terminalOrdinaryProjection x) hx).differentiableAt
        have h1 : HasFDerivAt (fun y => G (terminalOrdinaryProjectionRCLM n k y))
            ((fderiv ℝ G (terminalOrdinaryProjectionRCLM n k x)).comp
              (terminalOrdinaryProjectionRCLM n k)) x :=
          hgd.hasFDerivAt.comp x (terminalOrdinaryProjectionRCLM n k).hasFDerivAt
        simpa only [hP] using h1.fderiv
      simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
        terminalOrdinaryProjectionRCLM_pi_single_castAdd]
  · intro i
    refine ⟨0, analyticOnNhd_const, ?_⟩
    intro x hx
    have hxU : terminalOrdinaryProjection ⁻¹' U ∈ 𝓝 x :=
      (hU.preimage (terminalOrdinaryProjectionRCLM n k).continuous).mem_nhds hx
    have heq : F =ᶠ[𝓝 x]
        fun y => G (terminalOrdinaryProjection y) :=
      Filter.eventually_of_mem hxU fun y hy => hF y hy
    have hchain : fderiv ℝ (fun y => G (terminalOrdinaryProjection y)) x =
        (fderiv ℝ G (terminalOrdinaryProjection x)).comp
          (terminalOrdinaryProjectionRCLM n k) := by
      have hgd : DifferentiableAt ℝ G (terminalOrdinaryProjection x) :=
        (hG (terminalOrdinaryProjection x) hx).differentiableAt
      have h1 : HasFDerivAt (fun y => G (terminalOrdinaryProjectionRCLM n k y))
          ((fderiv ℝ G (terminalOrdinaryProjectionRCLM n k x)).comp
            (terminalOrdinaryProjectionRCLM n k)) x :=
        hgd.hasFDerivAt.comp x (terminalOrdinaryProjectionRCLM n k).hasFDerivAt
      simpa only [hP] using h1.fderiv
    simp only [heq.fderiv_eq, hchain, ContinuousLinearMap.comp_apply,
      terminalOrdinaryProjectionRCLM_pi_single_natAdd, map_zero, Pi.zero_apply]

theorem terminalCoefficient_jet_bounded {g : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b g) {K : Set (ComplexSpace n)}
    (hK : IsCompact K) (hKA : K ⊆ A.domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ M : ℝ, ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ K →
      ‖complexIndependentJet word
        (fun y => A.value (terminalOrdinaryProjection y)) x‖ ≤ M := by
  have hmain : ∀ word : List (ComplexDerivativeSlot (n + k)),
      ∃ G : ComplexSpace n → ℂ, AnalyticOnNhd ℝ G A.domain ∧
        ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ A.domain →
          complexIndependentJet word
            (fun y => A.value (terminalOrdinaryProjection y)) x =
              G (terminalOrdinaryProjection x) := by
    intro word
    induction word with
    | nil =>
      exact ⟨A.value, AnalyticOnNhd.restrictScalars (𝕜 := ℝ) A.analytic,
        fun x _ => rfl⟩
    | cons s rest ih =>
      obtain ⟨j, im⟩ := s
      obtain ⟨G, hG, hGj⟩ := ih
      obtain ⟨G', hG', hG'j⟩ := terminalCoefficient_exists_factor_step
        (U := A.domain) A.domain_open hG
        (F := fun y => complexIndependentJet rest
          (fun z => A.value (terminalOrdinaryProjection z)) y) (G := G) hGj j im
      exact ⟨G', hG', fun x hx => by
        simpa only [complexIndependentJet] using hG'j x hx⟩
  obtain ⟨G, hG, hGj⟩ := hmain word
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hG.continuousOn.mono hKA)
  exact ⟨M, fun x hx => by rw [hGj x (hKA hx)]; exact hM _ hx⟩

theorem terminalFiniteCoefficient_jet_majorant
    {g : ℝ → ComplexOrdinaryGerm b}
    (A : ∀ c, OrdinaryCoefficient n b (g c))
    {K : Set (ComplexSpace n)} (hK : IsCompact K)
    (J : Finset ℝ) (W : Finset (List (ComplexDerivativeSlot (n + k))))
    (hDomain : ∀ c ∈ J, K ⊆ (A c).domain) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ c ∈ J, ∀ word ∈ W, ∀ x : ComplexSpace (n + k),
        terminalOrdinaryProjection x ∈ K →
        ‖complexIndependentJet word
          (fun y => (A c).value (terminalOrdinaryProjection y)) x‖ ≤ B := by
  classical
  have hpairs : ∀ pairs : Finset (ℝ × List (ComplexDerivativeSlot (n + k))),
      pairs ⊆ J.product W →
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ q ∈ pairs, ∀ x : ComplexSpace (n + k),
          terminalOrdinaryProjection x ∈ K →
          ‖complexIndependentJet q.2
            (fun y => (A q.1).value (terminalOrdinaryProjection y)) x‖ ≤ B := by
    intro pairs hpairs
    induction pairs using Finset.induction_on with
    | empty =>
        refine ⟨0, le_rfl, ?_⟩
        intro q hq
        simp at hq
    | @insert q pairs hqNot ih =>
        obtain ⟨B₀, hB₀, hB₀bound⟩ := ih (by
          intro r hr
          exact hpairs (Finset.mem_insert_of_mem hr))
        have hc := (Finset.mem_product.mp (hpairs (Finset.mem_insert_self _ _))).1
        obtain ⟨M, hM⟩ := terminalCoefficient_jet_bounded (A q.1) hK
          (hDomain q.1 hc) q.2
        let B := max (max 0 M) B₀
        refine ⟨B, ?_, ?_⟩
        · exact (le_max_left 0 M).trans (le_max_left _ _)
        · intro r hr x hxK
          rcases Finset.mem_insert.mp hr with heq | hrTail
          · subst r
            exact (hM x hxK).trans (le_trans (le_max_right 0 M) (le_max_left _ _))
          · exact (hB₀bound r hrTail x hxK).trans (le_max_right _ _)
  obtain ⟨B, hB, hBbound⟩ := hpairs (J.product W) subset_rfl
  refine ⟨B, hB, ?_⟩
  intro c hc word hw x hxK
  exact hBbound (c, word) (Finset.mem_product.mpr ⟨hc, hw⟩) x hxK

end Hilbert16.PackageProofs.TerminalIsolation
