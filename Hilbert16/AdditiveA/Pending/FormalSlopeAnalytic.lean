import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # Analyticity of the formal slope coefficients -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem formalRoom_isOpen (S : AdditiveASpec) {ρ₀ η₀ : ℝ} :
    IsOpen (formalRoom S ρ₀ η₀) := by
  let profiles : FormalPoint S → ComplexSpace (S.slow.count + 1) :=
    fun Y i => Y (Fin.castAdd S.ordinaryDimension i)
  let parameters : FormalPoint S → ComplexSpace S.ordinaryDimension :=
    fun Y i => Y (Fin.natAdd (S.slow.count + 1) i)
  have hprofiles : Continuous profiles := by fun_prop
  have hparameters : Continuous (fun Y => parameters Y - complexify S.parameterCenter) := by
    fun_prop
  have hEq : formalRoom S ρ₀ η₀ =
      profiles ⁻¹' Metric.ball (0 : ComplexSpace (S.slow.count + 1)) ρ₀ ∩
        (fun Y => parameters Y - complexify S.parameterCenter) ⁻¹'
          Metric.ball (0 : ComplexSpace S.ordinaryDimension) η₀ := by
    ext Y
    simp [formalRoom, profiles, parameters, Metric.mem_ball]
  rw [hEq]
  exact (Metric.isOpen_ball.preimage hprofiles).inter
    (Metric.isOpen_ball.preimage hparameters)

private theorem formalFieldArgs_analyticAt (S : AdditiveASpec) :
    ∀ z : FormalPoint S × ℂ,
      AnalyticAt ℂ (fun y => formalFieldArgs S y.1 y.2) z := by
  intro z
  rw [analyticAt_pi_iff]
  intro i
  unfold formalFieldArgs
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact (analyticAt_pi_iff.mp analyticAt_fst)
        (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
    · fin_cases i
      simpa [Fin.append] using analyticAt_snd
  · simp only [Fin.append_right]
    exact (analyticAt_pi_iff.mp analyticAt_fst) (Fin.natAdd (S.slow.count + 1) i)

private theorem formalField_joint_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius) :
    AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => formalField S z.1 z.2)
      (formalRoom S ρ₀ η₀ ×ˢ Metric.ball (0 : ℂ) S.stateRadius) := by
  intro z hz
  have hroom := hz.1
  change ‖fun i : Fin (S.slow.count + 1) =>
    z.1 (Fin.castAdd S.ordinaryDimension i)‖ < ρ₀ ∧
    ‖(fun i : Fin S.ordinaryDimension =>
      z.1 (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < η₀ at hroom
  have hv : ‖z.2‖ < S.stateRadius := by simpa using hz.2
  have hXle :
      ‖fun i : Fin S.slow.count =>
        z.1 (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))‖ ≤
      ‖fun i : Fin (S.slow.count + 1) => z.1 (Fin.castAdd S.ordinaryDimension i)‖ := by
    refine (pi_norm_le_iff_of_nonneg (G := fun _ : Fin S.slow.count => ℂ)
      (x := fun i : Fin S.slow.count =>
        z.1 (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i)))
      (r := ‖fun i : Fin (S.slow.count + 1) =>
        z.1 (Fin.castAdd S.ordinaryDimension i)‖) (norm_nonneg _)).2 ?_
    intro i
    exact norm_le_pi_norm
      (fun k : Fin (S.slow.count + 1) => z.1 (Fin.castAdd S.ordinaryDimension k))
      (Fin.castAdd 1 i)
  have hX :
      ‖fun i : Fin S.slow.count =>
        z.1 (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))‖ < S.profileRadius :=
    lt_of_le_of_lt hXle (lt_of_lt_of_le hroom.1 hρS)
  have hEta :
      ‖(fun i : Fin S.ordinaryDimension =>
        z.1 (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ <
        S.parameterRadius := lt_of_lt_of_le hroom.2 hηS
  have hdomain : formalFieldArgs S z.1 z.2 ∈ S.field.domain := by
    simpa [formalFieldArgs] using S.larger_room
      (fun i : Fin S.slow.count =>
        z.1 (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))) z.2
      (fun i : Fin S.ordinaryDimension =>
        z.1 (Fin.natAdd (S.slow.count + 1) i)) hX hv hEta
  have hcomp := AnalyticAt.comp (g := S.field.value)
    (f := fun y : FormalPoint S × ℂ => formalFieldArgs S y.1 y.2)
    (S.field.analytic _ hdomain) (formalFieldArgs_analyticAt S z)
  simpa [formalField, Function.comp_def] using hcomp

private theorem formalGraphState_fst_zero (S : AdditiveASpec) (j : ℕ)
    (Y : FormalPoint S) : (formalGraphState S j).1 Y 0 = 0 := by
  induction j with
  | zero => simp [formalGraphState]
  | succ j ih => simp [formalGraphState, formalGraphStep, ih]

private theorem formalGraphState_fst_analytic (S : AdditiveASpec)
    {U : Set (FormalPoint S)} (hU : IsOpen U)
    (hgraph : ∀ j, AnalyticOnNhd ℂ (formalGraph S j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => (formalGraphState S j).1 z.1 z.2)
      (U ×ˢ (Set.univ : Set ℂ)) := by
  let V : Set (FormalPoint S × ℂ) := U ×ˢ (Set.univ : Set ℂ)
  have hV : IsOpen V := hU.prod isOpen_univ
  have hfst : AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => z.1) V :=
    by simpa using (ContinuousLinearMap.fst ℂ (FormalPoint S) ℂ).analyticOnNhd (s := V)
  have hsnd : AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => z.2) V :=
    by simpa using (ContinuousLinearMap.snd ℂ (FormalPoint S) ℂ).analyticOnNhd (s := V)
  induction j with
  | zero =>
      have hEq : (fun z : FormalPoint S × ℂ => (formalGraphState S 0).1 z.1 z.2) =
          fun _ => (0 : ℂ) := by funext z; simp [formalGraphState]
      rw [hEq]
      fun_prop
  | succ j ih =>
      have hcoeff : AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => formalGraph S (j + 1) z.1) V :=
        (hgraph (j + 1)).comp hfst (by intro z hz; exact hz.1)
      have hterm : AnalyticOnNhd ℂ
          (fun z : FormalPoint S × ℂ => formalGraph S (j + 1) z.1 * z.2 ^ (j + 1)) V :=
        hcoeff.mul (hsnd.pow (j + 1))
      have hEq : (fun z : FormalPoint S × ℂ => (formalGraphState S (j + 1)).1 z.1 z.2) =
          (fun z : FormalPoint S × ℂ => (formalGraphState S j).1 z.1 z.2) +
            (fun z : FormalPoint S × ℂ => formalGraph S (j + 1) z.1 * z.2 ^ (j + 1)) := by
        funext z
        rfl
      rw [hEq]
      exact ih.add hterm

private theorem formalGraphState_fst_succ_analytic (S : AdditiveASpec)
    {U : Set (FormalPoint S)} (hU : IsOpen U) (j : ℕ)
    (hprev : AnalyticOnNhd ℂ
      (fun z : FormalPoint S × ℂ => (formalGraphState S j).1 z.1 z.2)
      (U ×ˢ (Set.univ : Set ℂ)))
    (hnext : AnalyticOnNhd ℂ (formalGraph S (j + 1)) U) :
    AnalyticOnNhd ℂ
      (fun z : FormalPoint S × ℂ => (formalGraphState S (j + 1)).1 z.1 z.2)
      (U ×ˢ (Set.univ : Set ℂ)) := by
  let V : Set (FormalPoint S × ℂ) := U ×ˢ (Set.univ : Set ℂ)
  have hfst : AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => z.1) V := by
    simpa using (ContinuousLinearMap.fst ℂ (FormalPoint S) ℂ).analyticOnNhd (s := V)
  have hsnd : AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => z.2) V := by
    simpa using (ContinuousLinearMap.snd ℂ (FormalPoint S) ℂ).analyticOnNhd (s := V)
  have hcoeff : AnalyticOnNhd ℂ
      (fun z : FormalPoint S × ℂ => formalGraph S (j + 1) z.1) V :=
    hnext.comp hfst (by intro z hz; exact hz.1)
  have hterm : AnalyticOnNhd ℂ
      (fun z : FormalPoint S × ℂ => formalGraph S (j + 1) z.1 * z.2 ^ (j + 1)) V :=
    hcoeff.mul (hsnd.pow (j + 1))
  have hEq : (fun z : FormalPoint S × ℂ => (formalGraphState S (j + 1)).1 z.1 z.2) =
      (fun z : FormalPoint S × ℂ => (formalGraphState S j).1 z.1 z.2) +
        (fun z : FormalPoint S × ℂ => formalGraph S (j + 1) z.1 * z.2 ^ (j + 1)) := by
    funext z
    rfl
  rw [hEq]
  exact hprev.add hterm

private theorem iteratedDeriv_slice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {G : E × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G W) (x : E) (hx : (x, 0) ∈ W) (j : ℕ) :
    iteratedDeriv j (fun v => G (x, v)) 0 =
      iteratedFDeriv ℂ j G (x, 0) (fun _ => (0, 1)) := by
  let a : E × ℂ := (x, 0)
  let S : Set (E × ℂ) := (fun z : E × ℂ => z + a) ⁻¹' W
  let L : ℂ →L[ℂ] E × ℂ := ContinuousLinearMap.inr ℂ E ℂ
  let T : E × ℂ → ℂ := fun z => G (z + a)
  have hSopen : IsOpen S := by
    change IsOpen ((fun z : E × ℂ => z + a) ⁻¹' W)
    exact hW.preimage (continuous_id.add continuous_const)
  have hPreopen : IsOpen (L ⁻¹' S) := hSopen.preimage L.continuous
  have haS : (0 : E × ℂ) ∈ S := by
    change (0 : E × ℂ) + a ∈ W
    simpa [a] using hx
  have hL0 : L 0 ∈ S := by
    change L 0 + a ∈ W
    simpa [L, a] using hx
  have hT : ContDiffOn ℂ j T S := by
    intro z hz
    have hzW : z + a ∈ W := hz
    have hshift : AnalyticAt ℂ (fun y : E × ℂ => y + a) z := by fun_prop
    have hanalytic : AnalyticAt ℂ T z := by
      change AnalyticAt ℂ (G ∘ fun y : E × ℂ => y + a) z
      exact AnalyticAt.comp (f := fun y : E × ℂ => y + a) (hG (z + a) hzW) hshift
    exact hanalytic.contDiffAt.contDiffWithinAt
  have hcomp := L.iteratedFDerivWithin_comp_right (f := T) hT hSopen.uniqueDiffOn
    hPreopen.uniqueDiffOn hL0 (i := j) le_rfl
  have hTwithin : iteratedFDerivWithin ℂ j T S (0, 0) = iteratedFDeriv ℂ j T (0, 0) :=
    iteratedFDerivWithin_of_isOpen j hSopen (x := (0, 0)) (by
      change (0 : E × ℂ) + a ∈ W
      simpa [a] using hx)
  have hLinewithin :
      iteratedFDerivWithin ℂ j (T ∘ L) (L ⁻¹' S) 0 =
        iteratedFDeriv ℂ j (T ∘ L) 0 :=
    iteratedFDerivWithin_of_isOpen j hPreopen (x := 0) (by simpa using haS)
  have hEval := congrArg (fun f => f (fun _ : Fin j => (1 : ℂ))) hcomp
  have hcompEval :
      iteratedFDeriv ℂ j (T ∘ L) 0 (fun _ : Fin j => (1 : ℂ)) =
        iteratedFDeriv ℂ j T (0, 0) (fun _ : Fin j => (0, 1)) := by
    rw [← hLinewithin, ← hTwithin]
    simpa [L, ContinuousMultilinearMap.compContinuousLinearMap_apply] using hEval
  have hslice : (fun v : ℂ => G (x, v)) = T ∘ L := by
    funext v
    simp [T, L, a]
  calc
    iteratedDeriv j (fun v => G (x, v)) 0 =
        iteratedFDeriv ℂ j (fun v => G (x, v)) 0 (fun _ : Fin j => (1 : ℂ)) := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
    _ = iteratedFDeriv ℂ j (T ∘ L) 0 (fun _ : Fin j => (1 : ℂ)) := by rw [hslice]
    _ = iteratedFDeriv ℂ j T 0 (fun _ : Fin j => (0, 1)) := hcompEval
    _ = iteratedFDeriv ℂ j G (x, 0) (fun _ : Fin j => (0, 1)) := by
      have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℂ) (f := G) j a (0 : E × ℂ)
      have heval := congrArg (fun f : ContinuousMultilinearMap ℂ (fun _ : Fin j => E × ℂ) ℂ =>
        f (fun _ : Fin j => (0, 1))) hshift
      simpa [T, a] using heval

/-- The state Taylor coefficients at zero of a jointly analytic function depend
analytically on the remaining variables. -/
private theorem analyticOnNhd_iteratedDeriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {G : E × ℂ → ℂ} (hG : AnalyticOnNhd ℂ G W) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x => iteratedDeriv j (fun v => G (x, v)) 0) {x | (x, 0) ∈ W} := by
  let A : Set E := {x | (x, 0) ∈ W}
  let v : Fin j → E × ℂ := fun _ => (0, 1)
  let ev : ContinuousMultilinearMap ℂ (fun _ : Fin j => E × ℂ) ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f v
        map_add' := by intro f g; simp
        map_smul' := by intro c f; simp }
      (∏ i, ‖v i‖) (by intro f; simpa [mul_comm] using (f.le_opNorm v))
  have hAopen : IsOpen A := by
    change IsOpen ((fun x : E => (x, (0 : ℂ))) ⁻¹' W)
    exact hW.preimage (ContinuousLinearMap.inl ℂ E ℂ).continuous
  have hder : AnalyticOnNhd ℂ (fun y : E × ℂ => iteratedFDeriv ℂ j G y v) W := by
    have hc := ev.comp_analyticOnNhd (hG.iteratedFDeriv_of_isOpen hW j)
    have hEq : W.EqOn (fun y : E × ℂ => ev (iteratedFDeriv ℂ j G y))
        (fun y => iteratedFDeriv ℂ j G y v) := by
      intro y hy
      simp [ev, LinearMap.mkContinuous_apply]
    exact AnalyticOnNhd.congr hW hc hEq
  have hpair : AnalyticOnNhd ℂ (fun x : E => (x, (0 : ℂ))) A := by
    have hp := (ContinuousLinearMap.inl ℂ E ℂ).analyticOnNhd (s := A)
    have hpEq : A.EqOn (fun x : E => ContinuousLinearMap.inl ℂ E ℂ x)
        (fun x => (x, (0 : ℂ))) := by
      intro x hx
      simp [ContinuousLinearMap.inl_apply]
    exact AnalyticOnNhd.congr hAopen hp hpEq
  have hcomp := hder.comp hpair (by intro x hx; exact hx)
  have hEq : A.EqOn (fun x : E => iteratedFDeriv ℂ j G (x, 0) v)
      (fun x => iteratedDeriv j (fun w => G (x, w)) 0) := by
    intro x hx
    exact (iteratedDeriv_slice hW hG x hx j).symm
  have hcomp' : AnalyticOnNhd ℂ (fun x : E => iteratedFDeriv ℂ j G (x, 0) v) A := by
    simpa [A, Function.comp_def] using hcomp
  exact AnalyticOnNhd.congr hAopen hcomp' hEq

private theorem formalStateBall_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {P : E × ℂ → ℂ} {r : ℝ}
    (hP : AnalyticOnNhd ℂ P (U ×ˢ (Set.univ : Set ℂ))) :
    IsOpen {z : E × ℂ | z.1 ∈ U ∧ ‖P z‖ < r} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hUprod : IsOpen (U ×ˢ (Set.univ : Set ℂ)) := hU.prod isOpen_univ
  have hzprod : z ∈ U ×ˢ (Set.univ : Set ℂ) := ⟨hz.1, Set.mem_univ _⟩
  have hPball : P z ∈ Metric.ball (0 : ℂ) r := by simpa using hz.2
  have hnear := (hP z hzprod).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hPball)
  filter_upwards [hUprod.mem_nhds hzprod, hnear] with z' hz'prod hz'ball
  rcases hz'prod with ⟨hz'U, -⟩
  exact ⟨hz'U, by simpa using hz'ball⟩

private theorem formalEuler_analytic (S : AdditiveASpec) {U : Set (FormalPoint S)}
    (hU : IsOpen U) (f : FormalPoint S → ℂ) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (formalEuler S f) U := by
  have hderiv : AnalyticOnNhd ℂ (fun Y => fderiv ℂ f Y) U := hf.fderiv_of_isOpen hU
  have hcoord (i : Fin (S.slow.count + 1)) :
      AnalyticOnNhd ℂ (fun Y : FormalPoint S =>
        Y (Fin.castAdd S.ordinaryDimension i)) U := by
    have hp := (ContinuousLinearMap.proj (R := ℂ)
      (Fin.castAdd S.ordinaryDimension i) : FormalPoint S →L[ℂ] ℂ).analyticOnNhd (s := U)
    apply AnalyticOnNhd.congr hU hp
    intro Y hY
    rfl
  have hpartial (i : Fin (S.slow.count + 1)) :
      AnalyticOnNhd ℂ (fun Y => fderiv ℂ f Y
        (Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ))) U := by
    exact (ContinuousLinearMap.apply ℂ (Fₗ := ℂ)
      (Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ))).comp_analyticOnNhd hderiv
  have hterm (i : Fin (S.slow.count + 1)) : AnalyticOnNhd ℂ
      (fun Y => (additiveSlowWeight S.slow i : ℂ) *
        Y (Fin.castAdd S.ordinaryDimension i) *
          fderiv ℂ f Y (Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ))) U := by
    have hconst : AnalyticOnNhd ℂ
        (fun _ : FormalPoint S => (additiveSlowWeight S.slow i : ℂ)) U := analyticOnNhd_const
    exact (hconst.mul (hcoord i)).mul (hpartial i)
  have hsum : AnalyticOnNhd ℂ
      (∑ i : Fin (S.slow.count + 1), fun Y : FormalPoint S =>
        (additiveSlowWeight S.slow i : ℂ) *
          Y (Fin.castAdd S.ordinaryDimension i) *
            fderiv ℂ f Y (Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ))) U := by
    exact Finset.analyticOnNhd_sum Finset.univ (fun i _ => hterm i)
  unfold formalEuler
  simpa only [Finset.sum_fn] using hsum

private theorem formalDiagonal_analytic (S : AdditiveASpec) {U : Set (FormalPoint S)}
    (hU : IsOpen U) :
    AnalyticOnNhd ℂ (formalDiagonal S) U := by
  let i := Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)
  have hcoord : AnalyticOnNhd ℂ (fun Y : FormalPoint S => Y i) U := by
    have hp := (ContinuousLinearMap.proj (R := ℂ) i : FormalPoint S →L[ℂ] ℂ).analyticOnNhd
      (s := U)
    apply AnalyticOnNhd.congr hU hp
    intro Y hY
    rfl
  have hone : AnalyticOnNhd ℂ (fun Y : FormalPoint S => 1 + Y i) U :=
    analyticOnNhd_const.add hcoord
  have hsign : AnalyticOnNhd ℂ (fun _ : FormalPoint S => (S.sign : ℂ)) U := analyticOnNhd_const
  have hEq : formalDiagonal S = fun Y => (S.sign : ℂ) * (1 + Y i) := by
    funext Y
    rfl
  rw [hEq]
  exact hsign.mul hone

private theorem formalDiagonal_ne_zero (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hρ1 : ρ₀ ≤ 1 / 2) (Y : FormalPoint S) (hY : Y ∈ formalRoom S ρ₀ η₀) :
    formalDiagonal S Y ≠ 0 := by
  have hroom := hY
  change ‖fun i : Fin (S.slow.count + 1) =>
    Y (Fin.castAdd S.ordinaryDimension i)‖ < ρ₀ ∧ _ at hroom
  let Z := Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))
  have hZ : ‖Z‖ < 1 := by
    calc
      ‖Z‖ ≤ ‖fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i)‖ :=
        norm_le_pi_norm
          (fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i))
          (Fin.last S.slow.count)
      _ < ρ₀ := hroom.1
      _ ≤ 1 / 2 := hρ1
      _ < 1 := by norm_num
  have hone : 1 + Z ≠ 0 := by
    intro hz
    have hZeq : Z = -1 := by linear_combination hz
    have hnorm : ‖Z‖ = 1 := by rw [hZeq]; simp
    linarith
  have hsign : (S.sign : ℂ) ≠ 0 := by
    rcases S.sign_choice with h | h <;> simp [h]
  exact mul_ne_zero hsign (by simpa [formalDiagonal, Z] using hone)

private theorem formalForcing_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hRoomOpen : IsOpen (formalRoom S ρ₀ η₀))
    (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius)
    (P : FormalPoint S × ℂ → ℂ)
    (hP : AnalyticOnNhd ℂ P (formalRoom S ρ₀ η₀ ×ˢ (Set.univ : Set ℂ)))
    (hPzero : ∀ Y ∈ formalRoom S ρ₀ η₀, P (Y, 0) = 0) (j : ℕ) :
    AnalyticOnNhd ℂ (formalForcing S (fun Y h => P (Y, h)) j)
      (formalRoom S ρ₀ η₀) := by
  let U : Set (FormalPoint S) := formalRoom S ρ₀ η₀
  let W : Set (FormalPoint S × ℂ) :=
    {z | z.1 ∈ U ∧ ‖P z‖ < S.stateRadius}
  have hWopen : IsOpen W := by
    simpa [W, U] using formalStateBall_isOpen hRoomOpen hP (r := S.stateRadius)
  let F : FormalPoint S × ℂ → ℂ := fun z => formalField S z.1 (P z)
  have hF : AnalyticOnNhd ℂ F W := by
    intro z hz
    have hzV : (z.1, P z) ∈ U ×ˢ Metric.ball (0 : ℂ) S.stateRadius := by
      exact ⟨hz.1, by simpa using hz.2⟩
    have hmap : AnalyticAt ℂ (fun y : FormalPoint S × ℂ => (y.1, P y)) z := by
      exact analyticAt_fst.prod (hP z ⟨hz.1, Set.mem_univ _⟩)
    exact AnalyticAt.comp (g := fun y : FormalPoint S × ℂ => formalField S y.1 y.2)
      (f := fun y : FormalPoint S × ℂ => (y.1, P y))
      (formalField_joint_analytic S hρS hηS (z.1, P z) hzV) hmap
  have hslice := analyticOnNhd_iteratedDeriv_snd hWopen hF j
  have hroomSlice : AnalyticOnNhd ℂ
      (fun Y => iteratedDeriv j (fun h => F (Y, h)) 0) U := by
    apply hslice.mono
    intro Y hY
    refine ⟨hY, ?_⟩
    rw [hPzero Y hY]
    simpa using S.stateRadius_positive
  have hfactor : AnalyticOnNhd ℂ
      (fun _ : FormalPoint S => (j.factorial : ℂ)⁻¹) U := by fun_prop
  have hresult : AnalyticOnNhd ℂ
      (fun Y => iteratedDeriv j (fun h => F (Y, h)) 0 * (j.factorial : ℂ)⁻¹) U :=
    hroomSlice.mul hfactor
  apply AnalyticOnNhd.congr hRoomOpen hresult
  intro Y hY
  simp [formalForcing, F, div_eq_mul_inv]

private theorem formal_graph_analytic_complete (S : AdditiveASpec)
    {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρS : ρ₀ ≤ S.profileRadius)
    (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀) (hηS : η₀ ≤ S.parameterRadius) :
    IsOpen (formalRoom S ρ₀ η₀) ∧
      ∀ j, AnalyticOnNhd ℂ (formalGraph S j) (formalRoom S ρ₀ η₀) := by
  let U : Set (FormalPoint S) := formalRoom S ρ₀ η₀
  let V : Set (FormalPoint S × ℂ) := U ×ˢ (Set.univ : Set ℂ)
  have hU : IsOpen U := formalRoom_isOpen S
  have hDiagonal : AnalyticOnNhd ℂ (formalDiagonal S) U := formalDiagonal_analytic S hU
  have hstate : ∀ j : ℕ,
      AnalyticOnNhd ℂ (formalGraph S j) U ∧
      AnalyticOnNhd ℂ (fun z : FormalPoint S × ℂ => (formalGraphState S j).1 z.1 z.2) V ∧
      (∀ Y ∈ U, (formalGraphState S j).1 Y 0 = 0) := by
    intro j
    induction j with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · simpa [formalGraph, formalGraphState] using
            (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : FormalPoint S => (0 : ℂ)) U)
        · simpa [formalGraphState] using
            (analyticOnNhd_const : AnalyticOnNhd ℂ
              (fun _ : FormalPoint S × ℂ => (0 : ℂ)) V)
        · intro Y hY
          simp [formalGraphState]
    | succ j ih =>
        obtain ⟨hGraphPrev, hPprev, hPzero⟩ := ih
        have hEuler : AnalyticOnNhd ℂ (formalEuler S (formalGraph S j)) U :=
          formalEuler_analytic S hU (formalGraph S j) hGraphPrev
        have hForcing : AnalyticOnNhd ℂ
            (formalForcing S (formalGraphState S j).1 j) U := by
          exact formalForcing_analytic S hU hρS hηS
            (fun z : FormalPoint S × ℂ => (formalGraphState S j).1 z.1 z.2)
            hPprev hPzero j
        have hdiagInv : AnalyticOnNhd ℂ (fun Y => (formalDiagonal S Y)⁻¹) U :=
          hDiagonal.inv (fun Y hY => formalDiagonal_ne_zero S hρ1 Y hY)
        have hscalar : AnalyticOnNhd ℂ (fun _ : FormalPoint S => (j : ℂ)) U :=
          analyticOnNhd_const
        have hnumerator : AnalyticOnNhd ℂ
            (fun Y => formalEuler S (formalGraph S j) Y -
              (j : ℂ) * formalGraph S j Y -
              formalForcing S (formalGraphState S j).1 j Y) U := by
          exact hEuler.sub (hscalar.mul hGraphPrev) |>.sub hForcing
        have hGraphNext : AnalyticOnNhd ℂ (formalGraph S (j + 1)) U := by
          change AnalyticOnNhd ℂ
            (fun Y => (formalDiagonal S Y)⁻¹ *
              (formalEuler S (formalGraph S j) Y -
                (j : ℂ) * formalGraph S j Y -
                formalForcing S (formalGraphState S j).1 j Y)) U
          exact hdiagInv.mul hnumerator
        refine ⟨hGraphNext,
          formalGraphState_fst_succ_analytic S hU j hPprev hGraphNext, ?_⟩
        intro Y hY
        simp [formalGraphState, formalGraphStep, hPzero Y hY]
  exact ⟨hU, fun j => (hstate j).1⟩


/- Proof sketch. As in `formal_graph_analytic`: `(Y, v) ↦ formalStateSlope S Y v` is the
`v`-derivative of the jointly analytic `(Y, v) ↦ formalField S Y v` (on `room × ball 0 S.stateRadius`,
`S.larger_room`), hence jointly analytic (`fderiv` applied to `(0, 1)`). Compose with
`(Y, h) ↦ (Y, (formalGraphState S j).1 Y h)`, analytic with value `0` at `h = 0` (induction as in
`formal_graph_analytic`), near `room × {0}`, and take the `j`-th `h`-derivative at `0`. -/
/-- The formal slope coefficients are analytic on the formal room. -/
theorem formal_slope_analytic (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) :
    ∀ j, AnalyticOnNhd ℂ (formalSlope S j) (formalRoom S ρ₀ η₀) := by
  obtain ⟨hRoomOpen, hGraph⟩ :=
    formal_graph_analytic_complete S hρ₀ hρS hρ1 hη₀ hηS
  intro j
  let room : Set (FormalPoint S) := formalRoom S ρ₀ η₀
  let P : FormalPoint S × ℂ → ℂ := fun z => (formalGraphState S j).1 z.1 z.2
  let V : Set (FormalPoint S × ℂ) := room ×ˢ Metric.ball (0 : ℂ) S.stateRadius
  have hVopen : IsOpen V := hRoomOpen.prod Metric.isOpen_ball
  have hPanalytic : AnalyticOnNhd ℂ P (room ×ˢ (Set.univ : Set ℂ)) := by
    exact formalGraphState_fst_analytic S hRoomOpen hGraph j
  let H : FormalPoint S × ℂ → ℂ := fun z => formalField S z.1 z.2
  have hH : AnalyticOnNhd ℂ H V := by
    simpa [H, V, room] using formalField_joint_analytic S hρS hηS
  let e : FormalPoint S × ℂ := (0, 1)
  have hderivAnalytic : AnalyticOnNhd ℂ (fun z => fderiv ℂ H z e) V := by
    exact (ContinuousLinearMap.apply ℂ (Fₗ := ℂ) e).comp_analyticOnNhd
      (hH.fderiv_of_isOpen hVopen)
  have hstateSlope_eq (Y : FormalPoint S) (v : ℂ) (hY : Y ∈ room)
      (hv : ‖v‖ < S.stateRadius) :
      formalStateSlope S Y v = fderiv ℂ H (Y, v) e := by
    have hcurve : HasFDerivAt (fun w : ℂ => (Y, w))
        (ContinuousLinearMap.inr ℂ (FormalPoint S) ℂ) v := hasFDerivAt_prodMk_right Y v
    have hcomp := (hH (Y, v) ⟨hY, by simpa using hv⟩).differentiableAt.hasFDerivAt.comp v hcurve
    change deriv (fun w : ℂ => H (Y, w)) v = fderiv ℂ H (Y, v) e
    simpa [e, Function.comp_def] using hcomp.hasDerivAt.deriv
  let W : Set (FormalPoint S × ℂ) :=
    {z | z.1 ∈ room ∧ ‖P z‖ < S.stateRadius}
  have hWopen' : IsOpen W := by
    simpa [W, room] using formalStateBall_isOpen hRoomOpen hPanalytic (r := S.stateRadius)
  let G : FormalPoint S × ℂ → ℂ := fun z => formalStateSlope S z.1 (P z)
  have hG : AnalyticOnNhd ℂ G W := by
    intro z hz
    have hz' : (z.1, P z) ∈ V := by
      exact ⟨hz.1, by simpa [Metric.mem_ball] using hz.2⟩
    have hmap : AnalyticAt ℂ (fun y : FormalPoint S × ℂ => (y.1, P y)) z := by
      exact analyticAt_fst.prod (hPanalytic z ⟨hz.1, Set.mem_univ _⟩)
    have hcomp : AnalyticAt ℂ (fun y => fderiv ℂ H (y.1, P y) e) z := by
      exact AnalyticAt.comp (g := fun w : FormalPoint S × ℂ => fderiv ℂ H w e)
        (f := fun y : FormalPoint S × ℂ => (y.1, P y))
        (hderivAnalytic (z.1, P z) hz') hmap
    have hEq : Filter.EventuallyEq (nhds z)
        (fun y : FormalPoint S × ℂ => fderiv ℂ H (y.1, P y) e) G := by
      filter_upwards [hWopen'.mem_nhds hz] with y hy
      have hyv : ‖P y‖ < S.stateRadius := hy.2
      exact (hstateSlope_eq y.1 (P y) hy.1 hyv).symm
    exact hcomp.congr hEq
  have hslice := analyticOnNhd_iteratedDeriv_snd hWopen' hG j
  have hroomSlice : AnalyticOnNhd ℂ
      (fun Y => iteratedDeriv j (fun h => G (Y, h)) 0) room := by
    apply hslice.mono
    intro Y hY
    have hzero : P (Y, 0) = 0 := by
      simpa [P] using formalGraphState_fst_zero S j Y
    refine ⟨hY, ?_⟩
    rw [hzero]
    simpa using S.stateRadius_positive
  have hfactor : AnalyticOnNhd ℂ
      (fun _ : FormalPoint S => (j.factorial : ℂ)⁻¹) room := by fun_prop
  have hresult : AnalyticOnNhd ℂ
      (fun Y => iteratedDeriv j (fun h => G (Y, h)) 0 * (j.factorial : ℂ)⁻¹) room :=
    hroomSlice.mul hfactor
  apply AnalyticOnNhd.congr hRoomOpen hresult
  intro Y hY
  simp [formalSlope, G, P, div_eq_mul_inv]

end Hilbert16.AdditiveA
