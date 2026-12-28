import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.TerminalRequest
/-!
# The smaller ordinary room of the terminal recoupling

A small ball around the germ lies in the old ordinary rooms and in the
coefficient rooms of the selected terminal child and of the finitely many
children below the transition bound, and every earlier terminal coefficient,
having zero germ, vanishes on it.
Source: 03-separation.tex:93–94, 1094–1099, 1118–1150.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

open Filter Topology in
/-- The real inclusion into the complexes has derivative one. -/
private theorem terminalRoomHasDerivAtOfRealCLM :
    HasDerivAt (⇑Complex.ofRealCLM) 1 (0 : ℝ) := by
  have h2 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))
  simpa [Complex.ofRealCLM_apply, Complex.ofReal_one] using h2

open Filter Topology in
/-- Restricting a complex-differentiable function to the real line through
`x` in direction `v` gives derivative `f' v` at `0`. Complex partials are
thus limits along real directions. -/
private theorem terminalRoomHasDerivAtRealLine {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup M] [NormedSpace ℂ M]
    {f : E → M} {f' : E →L[ℂ] M} {x v : E}
    (h : HasFDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => f (x + (Complex.ofRealCLM t) • v)) (f' v) 0 := by
  have hsm : HasDerivAt (fun t : ℝ => (Complex.ofRealCLM t) • v) ((1 : ℂ) • v) 0 :=
    terminalRoomHasDerivAtOfRealCLM.smul_const v
  have hadd : HasDerivAt (fun t : ℝ => x + (Complex.ofRealCLM t) • v) ((1 : ℂ) • v) 0 :=
    hsm.const_add x
  have hxy : x = (fun t : ℝ => x + (Complex.ofRealCLM t) • v) 0 := by
    simp [Complex.ofRealCLM_apply]
  have hR : HasFDerivAt f (f'.restrictScalars ℝ) x := h.restrictScalars ℝ
  have hcomp : HasDerivAt (f ∘ fun t : ℝ => x + (Complex.ofRealCLM t) • v)
      ((f'.restrictScalars ℝ) ((1 : ℂ) • v)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hR hadd hxy
  simpa [Function.comp_def, one_smul] using hcomp

open Filter Topology in
/-- First derivatives agree: a holomorphic function and a second one agreeing
with it on the real points of a ball have equal complex derivatives at a real
point of the ball. Complex-linearity reduces equality to the real basis
directions, where `terminalRoomHasDerivAtRealLine` plus eventual agreement on
the real curve applies. -/
private theorem terminalRoomFderivAgree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {F G : ComplexSpace n → M}
    {F' G' : ComplexSpace n →L[ℂ] M}
    (hF : HasFDerivAt F F' (fun j => ((x₀ j : ℝ) : ℂ)))
    (hG : HasFDerivAt G G' (fun j => ((x₀ j : ℝ) : ℂ)))
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (hagree : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      F (fun j => ((x j : ℝ) : ℂ)) = G (fun j => ((x j : ℝ) : ℂ))) :
    F' = G' := by
  have hdir : ∀ i : Fin n,
      F' (Pi.single i 1) = G' (Pi.single i 1) := by
    intro i
    set s : Space n := Pi.single i 1 with hs
    set y : ℝ → Space n := fun t j => x₀ j + t * s j with hy
    have hcast : ∀ t : ℝ, (fun j => (((y t j : ℝ)) : ℂ)) =
        (fun j => ((x₀ j : ℝ) : ℂ)) + (Complex.ofRealCLM t) • Pi.single i (1 : ℂ) := by
      intro t
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, Complex.ofRealCLM_apply]
      by_cases hj : j = i
      · subst hj
        simp only [hy, hs, Pi.single_eq_same]
        push_cast
        ring
      · simp only [hy, hs, Pi.single_eq_of_ne hj]
        push_cast
        ring
    have hcurve : HasDerivAt
        (fun t : ℝ => (fun j => ((x₀ j : ℝ) : ℂ)) + (Complex.ofRealCLM t) • Pi.single i (1 : ℂ))
        ((1 : ℂ) • Pi.single i (1 : ℂ)) 0 :=
      (terminalRoomHasDerivAtOfRealCLM.smul_const _).const_add _
    have hcont : ContinuousAt (fun t : ℝ => (fun j => (((y t j : ℝ)) : ℂ))) 0 := by
      rw [funext hcast]
      exact hcurve.continuousAt
    have hy0 : (fun j => (((y 0 j : ℝ)) : ℂ)) = (fun j => ((x₀ j : ℝ) : ℂ)) := by
      funext j
      simp [hy]
    have hmem0 : (fun j => (((y 0 j : ℝ)) : ℂ)) ∈ Metric.ball c r := by
      rw [hy0]
      exact hmem
    have hmem_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
        (fun j => (((y t j : ℝ)) : ℂ)) ∈ Metric.ball c r :=
      hcont.eventually (Metric.isOpen_ball.mem_nhds hmem0)
    have hag_ev : (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => G (fun j => (((y t j : ℝ)) : ℂ))) := by
      filter_upwards [hmem_ev] with t ht
      exact hagree (y t) ht
    have hfun : (fun t : ℝ => F ((fun j => ((x₀ j : ℝ) : ℂ)) +
        (Complex.ofRealCLM t) • Pi.single i (1 : ℂ)))
        = (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ))) := by
      funext t
      rw [hcast t]
    have hFline : HasDerivAt (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ)))
        (F' (Pi.single i 1)) 0 := by
      have h0 := terminalRoomHasDerivAtRealLine hF (v := Pi.single i (1 : ℂ))
      rwa [hfun] at h0
    have hGline : HasDerivAt (fun t : ℝ => G (fun j => (((y t j : ℝ)) : ℂ)))
        (G' (Pi.single i 1)) 0 := by
      have h0 := terminalRoomHasDerivAtRealLine hG (v := Pi.single i (1 : ℂ))
      have hgun : (fun t : ℝ => G ((fun j => ((x₀ j : ℝ) : ℂ)) +
          (Complex.ofRealCLM t) • Pi.single i (1 : ℂ)))
          = (fun t : ℝ => G (fun j => (((y t j : ℝ)) : ℂ))) := by
        funext t
        rw [hcast t]
      rwa [hgun] at h0
    have hGline' : HasDerivAt (fun t : ℝ => F (fun j => (((y t j : ℝ)) : ℂ)))
        (G' (Pi.single i 1)) 0 :=
      hGline.congr_of_eventuallyEq hag_ev
    exact hFline.unique hGline'
  have hexpand : ∀ L : ComplexSpace n →L[ℂ] M, ∀ v : ComplexSpace n,
      L v = ∑ i, (v i) • L (Pi.single i 1) := by
    intro L v
    have hb := (Pi.basisFun ℂ (Fin n)).sum_repr v
    conv_lhs => rw [← hb]
    simp only [map_sum, map_smul, Pi.basisFun_apply, Pi.basisFun_repr]
  apply ContinuousLinearMap.ext
  intro v
  rw [hexpand F' v, hexpand G' v]
  apply Finset.sum_congr rfl
  intro i _
  rw [hdir i]

open Filter Topology in
/-- All iterated derivatives agree: a holomorphic function and a second one
agreeing with it on the real points of a ball have equal iterated derivatives
at a real point, to every order. Induction via `iteratedFDeriv_succ_apply_right`,
with the derivative slices fed back through `terminalRoomFderivAgree`. -/
private theorem terminalRoomIteratedFDerivAgree {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n}
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (k : ℕ) {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [CompleteSpace M]
    {Φ Ψ : ComplexSpace n → M}
    (hΦ : AnalyticOnNhd ℂ Φ (Metric.ball c r))
    (hΨ : AnalyticOnNhd ℂ Ψ (Metric.ball c r))
    (hag : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      Φ (fun j => ((x j : ℝ) : ℂ)) = Ψ (fun j => ((x j : ℝ) : ℂ))) :
    iteratedFDeriv ℂ k Φ (fun j => ((x₀ j : ℝ) : ℂ)) =
      iteratedFDeriv ℂ k Ψ (fun j => ((x₀ j : ℝ) : ℂ)) := by
  revert M Φ Ψ hΦ hΨ hag
  induction k with
  | zero =>
    intro M _ _ _ Φ Ψ hΦ hΨ hag
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply]
    exact hag x₀ hmem
  | succ k ih =>
    intro M _ _ _ Φ Ψ hΦ hΨ hag
    have hag_deriv : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
        fderiv ℂ Φ (fun j => ((x j : ℝ) : ℂ)) =
          fderiv ℂ Ψ (fun j => ((x j : ℝ) : ℂ)) := by
      intro x hx
      exact terminalRoomFderivAgree
        ((hΦ _ hx).differentiableAt.hasFDerivAt)
        ((hΨ _ hx).differentiableAt.hasFDerivAt)
        hx hag
    have hIH := ih (M := ComplexSpace n →L[ℂ] M)
      (Φ := fun y => fderiv ℂ Φ y) (Ψ := fun y => fderiv ℂ Ψ y)
      hΦ.fderiv hΨ.fderiv hag_deriv
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, hIH]

open Filter Topology in
/-- Local half of the identity theorem: two holomorphic functions agreeing on
the real points of a ball agree throughout a complex neighbourhood of each
real point. Each function equals the sum of its iterated-derivative Taylor
series (`HasFPowerSeriesOnBall.hasSum_iteratedFDeriv`), and the two series
coincide termwise by `terminalRoomIteratedFDerivAgree`. -/
private theorem terminalRoomEventuallyEq {n : ℕ} {c : ComplexSpace n} {r : ℝ}
    {x₀ : Space n} {F G : ComplexSpace n → ℂ}
    (hFan : AnalyticOnNhd ℂ F (Metric.ball c r))
    (hGan : AnalyticOnNhd ℂ G (Metric.ball c r))
    (hmem : (fun j => ((x₀ j : ℝ) : ℂ)) ∈ Metric.ball c r)
    (hagree : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈ Metric.ball c r →
      F (fun j => ((x j : ℝ) : ℂ)) = G (fun j => ((x j : ℝ) : ℂ))) :
    F =ᶠ[𝓝 (fun j => ((x₀ j : ℝ) : ℂ))] G := by
  obtain ⟨_, _, hF⟩ := hFan _ hmem
  obtain ⟨_, _, hG⟩ := hGan _ hmem
  have eF : ∀ᶠ y in 𝓝 (0 : ComplexSpace n),
      HasSum (fun n_ => ((Nat.factorial n_ : ℂ))⁻¹ •
        iteratedFDeriv ℂ n_ F (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y))
        (F ((fun j => ((x₀ j : ℝ) : ℂ)) + y)) := by
    filter_upwards [Metric.eball_mem_nhds (0 : ComplexSpace n) hF.r_pos] with y hy
    exact hF.hasSum_iteratedFDeriv hy
  have eG : ∀ᶠ y in 𝓝 (0 : ComplexSpace n),
      HasSum (fun n_ => ((Nat.factorial n_ : ℂ))⁻¹ •
        iteratedFDeriv ℂ n_ G (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y))
        (G ((fun j => ((x₀ j : ℝ) : ℂ)) + y)) := by
    filter_upwards [Metric.eball_mem_nhds (0 : ComplexSpace n) hG.r_pos] with y hy
    exact hG.hasSum_iteratedFDeriv hy
  have h0 : ∀ᶠ y in 𝓝 (0 : ComplexSpace n),
      F ((fun j => ((x₀ j : ℝ) : ℂ)) + y) =
        G ((fun j => ((x₀ j : ℝ) : ℂ)) + y) := by
    filter_upwards [eF, eG] with y hFy hGy
    have hterms : ∀ n_ : ℕ, ((Nat.factorial n_ : ℂ))⁻¹ •
          iteratedFDeriv ℂ n_ F (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y) =
          ((Nat.factorial n_ : ℂ))⁻¹ •
            iteratedFDeriv ℂ n_ G (fun j => ((x₀ j : ℝ) : ℂ)) (fun _ => y) := by
      intro n_
      rw [terminalRoomIteratedFDerivAgree hmem n_ hFan hGan hagree]
    rw [← funext hterms] at hGy
    exact hFy.unique hGy
  have hsub : Tendsto (fun z : ComplexSpace n => z - (fun j => ((x₀ j : ℝ) : ℂ)))
      (𝓝 (fun j => ((x₀ j : ℝ) : ℂ))) (𝓝 0) := by
    have h2 : Tendsto (fun z : ComplexSpace n => z - (fun j => ((x₀ j : ℝ) : ℂ)))
        (𝓝 (fun j => ((x₀ j : ℝ) : ℂ)))
        (𝓝 ((fun j => ((x₀ j : ℝ) : ℂ)) - (fun j => ((x₀ j : ℝ) : ℂ)))) :=
      tendsto_id.sub tendsto_const_nhds
    simpa using h2
  have hshift := hsub.eventually h0
  have hfin : ∀ᶠ z in 𝓝 (fun j => ((x₀ j : ℝ) : ℂ)), F z = G z := by
    simpa using hshift
  exact hfin

open Filter Topology in
/-- Real and complex points of the ordinary rooms have the same coordinate
distances. -/
private theorem terminalRoomDistReal {n : ℕ} (x y : Space n) {d : ℝ} (hd : 0 < d)
    (h : dist (fun j => ((x j : ℝ) : ℂ)) (fun j => ((y j : ℝ) : ℂ)) < d) : dist x y < d := by
  rw [dist_pi_lt_iff hd] at h ⊢
  intro j
  have hj : dist ((x j : ℝ) : ℂ) ((y j : ℝ) : ℂ) = dist (x j) (y j) := by
    rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  rw [← hj]
  exact h j

open Filter Topology in
/-- A holomorphic function whose real restriction has zero germ at a real
point vanishes on a complex neighbourhood of that point: agreement with the
zero function on the real points of a ball spreads by the local identity
theorem. -/
private theorem terminalRoomEventuallyZero {n : ℕ} {b : Space n}
    {Dom : Set (ComplexSpace n)} (hD : IsOpen Dom) (hb : (fun j => (b j : ℂ)) ∈ Dom)
    {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f Dom)
    (hreal : ∀ᶠ t in 𝓝 b, f (fun j => (t j : ℂ)) = 0) :
    ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), f z = 0 := by
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hD _ hb
  obtain ⟨η, hη, hηW⟩ := Metric.eventually_nhds_iff.mp hreal
  have hagree : ∀ x : Space n, (fun j => ((x j : ℝ) : ℂ)) ∈
      Metric.ball (fun j => ((b j : ℝ) : ℂ)) (min r η) →
      f (fun j => ((x j : ℝ) : ℂ)) = (fun _ => (0 : ℂ)) (fun j => ((x j : ℝ) : ℂ)) := by
    intro x hx
    have hx' : dist (fun j => ((x j : ℝ) : ℂ)) (fun j => ((b j : ℝ) : ℂ)) < min r η := by
      rwa [Metric.mem_ball] at hx
    have hxd : dist x b < η :=
      terminalRoomDistReal x b hη (lt_of_lt_of_le hx' (min_le_right r η))
    exact hηW hxd
  have hfin := terminalRoomEventuallyEq (F := f) (G := fun _ => (0 : ℂ))
    (hf.mono fun z hz =>
      hrD (Metric.ball_subset_ball (min_le_left r η) hz)) analyticOnNhd_const
    (Metric.mem_ball_self (lt_min hr hη)) hagree
  exact hfin.mono fun z hz => by simpa using hz

open Filter Topology in
theorem exists_terminal_room {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (earlier : EarlierTerminalZero G a) :
    ∃ room : OrdinaryRoom n b,
      room.smaller ⊆ G.request.ordinary.smaller ∧ room.larger ⊆ G.request.ordinary.larger ∧
      (∀ sign, room.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ room.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      ∀ sign, ∃ K : Set (ComplexSpace n), IsCompact K ∧ room.larger ⊆ K ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
          c < max 0 (childBudget a) + 1 →
            K ⊆ (C.coefficient sign (Function.update ell p c)).domain := by
  classical
  have haM : a < max 0 (childBudget a) + 1 := by
    unfold childBudget
    rcases le_or_gt 0 a with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : (0 : ℝ) ≤ a + 1)]
      linarith
    · rw [max_eq_right h.le, zero_add, max_eq_right (by linarith : (0 : ℝ) ≤ 1)]
      linarith
  set T : Set ℝ := insert a
    ((C.tree.children true p (prefixCoefficients ell p) ∪
      C.tree.children false p (prefixCoefficients ell p)) ∩ Set.Iic (max 0 (childBudget a) + 1))
    with hTdef
  have hTfin : T.Finite :=
    Set.Finite.insert a
      ((((C.tree.children_left_finite true p (prefixCoefficients ell p)
          (max 0 (childBudget a) + 1)).union
        (C.tree.children_left_finite false p (prefixCoefficients ell p)
          (max 0 (childBudget a) + 1)))).subset
        (by
          intro x hx
          rcases hx with ⟨h1 | h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩))
  have hST : earlierChildSet C p ell a ⊆ T := by
    intro c hc
    change (c ∈ C.tree.children true p (prefixCoefficients ell p) ∨
      c ∈ C.tree.children false p (prefixCoefficients ell p)) ∧ c < a at hc
    obtain ⟨hc1, hc2⟩ := hc
    exact Set.mem_insert_of_mem _ ⟨hc1, (hc2.trans haM).le⟩
  -- every earlier terminal coefficient vanishes near the germ point
  have hvanish : ∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)),
        (C.coefficient sign (Function.update ell p c)).value z = 0 := by
    intro c hc sign
    have hz0 : (C.tree.array sign).coeff
        (exponentOfCoordinates m (Function.update ell p c)) = 0 := earlier c hc sign
    have hcoe := (C.coefficient sign (Function.update ell p c)).coefficient_germ
    have hzero : (((C.tree.array sign).coeff
        (exponentOfCoordinates m (Function.update ell p c)) : ComplexOrdinaryGerm b) :
        Germ (𝓝 b) ℂ) = (0 : Germ (𝓝 b) ℂ) := by
      rw [hz0, ZeroMemClass.coe_zero]
    have hreal : ∀ᶠ t in 𝓝 b,
        (C.coefficient sign (Function.update ell p c)).value (fun j => (t j : ℂ)) = 0 := by
      have h1 : ((fun t : Space n =>
          (C.coefficient sign (Function.update ell p c)).value (fun j => (t j : ℂ))) :
          Germ (𝓝 b) ℂ) = (0 : Germ (𝓝 b) ℂ) :=
        hcoe.trans hzero
      have h2 : (0 : Germ (𝓝 b) ℂ) = ((0 : Space n → ℂ) : Germ (𝓝 b) ℂ) :=
        Germ.coe_zero.symm
      have h3 : (fun t : Space n =>
          (C.coefficient sign (Function.update ell p c)).value (fun j => (t j : ℂ))) =ᶠ[𝓝 b]
          (0 : Space n → ℂ) := Germ.coe_eq.mp (h1.trans h2)
      exact h3.mono fun t ht => by simpa using ht
    exact terminalRoomEventuallyZero
      (C.coefficient sign (Function.update ell p c)).domain_open
      (C.coefficient sign (Function.update ell p c)).contains_germ
      (C.coefficient sign (Function.update ell p c)).analytic hreal
  -- one ball around the germ point serving every listed open condition
  have hevT : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), ∀ c ∈ T, ∀ sign : Bool,
      z ∈ (C.coefficient sign (Function.update ell p c)).domain ∧
      (c ∈ earlierChildSet C p ell a →
        (C.coefficient sign (Function.update ell p c)).value z = 0) := by
    rw [hTfin.eventually_all]
    intro c _
    have h1t := (C.coefficient true (Function.update ell p c)).domain_open.mem_nhds
      (C.coefficient true (Function.update ell p c)).contains_germ
    have h1f := (C.coefficient false (Function.update ell p c)).domain_open.mem_nhds
      (C.coefficient false (Function.update ell p c)).contains_germ
    have hdom : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), ∀ sign : Bool,
        z ∈ (C.coefficient sign (Function.update ell p c)).domain := by
      filter_upwards [h1t, h1f] with z ht hf sign
      cases sign with
      | false => exact hf
      | true => exact ht
    by_cases hcs : c ∈ earlierChildSet C p ell a
    · filter_upwards [hdom, hvanish c hcs true, hvanish c hcs false] with z hd ht hf sign
      refine ⟨hd sign, fun _ => ?_⟩
      cases sign with
      | false => exact hf
      | true => exact ht
    · filter_upwards [hdom] with z hd sign
      exact ⟨hd sign, fun h => absurd h hcs⟩
  have hev : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), z ∈ G.request.ordinary.smaller ∧
      ∀ c ∈ T, ∀ sign : Bool,
      z ∈ (C.coefficient sign (Function.update ell p c)).domain ∧
      (c ∈ earlierChildSet C p ell a →
        (C.coefficient sign (Function.update ell p c)).value z = 0) :=
    (show ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), z ∈ G.request.ordinary.smaller by
      exact G.request.ordinary.smaller_open.mem_nhds
        G.request.ordinary.contains_germ).and hevT
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hδmem : ∀ z ∈ Metric.ball (fun j => (b j : ℂ)) δ,
      z ∈ G.request.ordinary.smaller ∧ ∀ c ∈ T, ∀ sign : Bool,
      z ∈ (C.coefficient sign (Function.update ell p c)).domain ∧
      (c ∈ earlierChildSet C p ell a →
        (C.coefficient sign (Function.update ell p c)).value z = 0) := hδball
  -- the room: concentric balls with a fixed slack
  have hr : 0 < δ / 4 := by positivity
  have hclosed : ∀ x ∈ closure (Metric.ball (fun j => (b j : ℂ)) (δ / 4)),
      dist x (fun j => (b j : ℂ)) ≤ δ / 4 := fun x hx =>
    Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
  have hball : ∀ ε, 0 < ε → ε ≤ δ →
      Metric.ball (fun j => (b j : ℂ)) ε ⊆ Metric.ball (fun j => (b j : ℂ)) δ :=
    fun ε _ hε => Metric.ball_subset_ball hε
  refine ⟨⟨Metric.ball (fun j => (b j : ℂ)) (δ / 4),
    Metric.ball (fun j => (b j : ℂ)) (δ / 2),
    Metric.isOpen_ball,
    Metric.isOpen_ball,
    convex_ball _ _,
    convex_ball _ _,
    Metric.mem_ball_self (by positivity),
    (isCompact_closedBall _ (δ / 4)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall,
    (isCompact_closedBall (fun j => (b j : ℂ)) (δ / 2)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall,
    ?_,
    δ / 8,
    by positivity,
    ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply Metric.mem_ball.mpr
    have h := hclosed x hx
    linarith
  · intro x hx z hz
    apply Metric.mem_ball.mpr
    have hx' := hclosed x hx
    have hz' := Metric.mem_ball.mp hz
    have htriangle := dist_triangle z x (fun j => (b j : ℂ))
    linarith
  · intro z hz
    exact (hδmem z (hball (δ / 4) hr (by linarith) hz)).1
  · intro z hz
    exact G.request.ordinary.closure_inside
      (subset_closure (hδmem z (hball (δ / 2) (by positivity) (by linarith) hz)).1)
  · intro sign z hz
    exact ((hδmem z (hball (δ / 2) (by positivity) (by linarith) hz)).2 a
      (Set.mem_insert a _) sign).1
  · intro c hc sign t ht
    exact ((hδmem t (hball (δ / 2) (by positivity) (by linarith) ht)).2 c (hST hc) sign).2 hc
  · intro sign
    refine ⟨Metric.closedBall (fun j => (b j : ℂ)) (δ / 2), isCompact_closedBall _ _,
      Metric.ball_subset_closedBall, ?_⟩
    intro c hc1 hc2
    have hcT : c ∈ T := by
      rcases hc1 with hca | hch
      · rw [hca]; exact Set.mem_insert a _
      · refine Set.mem_insert_of_mem _ ⟨?_, hc2.le⟩
        cases sign with
        | true => exact Or.inl hch
        | false => exact Or.inr hch
    intro z hz
    apply ((hδmem z ?_).2 c hcT sign).1
    exact Metric.closedBall_subset_ball (by linarith) hz

end Hilbert16.Separation
