import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OneScaleGeometryCompletionGoal
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagPaths.DerivBounds
/-! # Higher finite jets on one exponential source band -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

private theorem oneScale_smallestNode (P : FreePath singleFreeSignature) :
    P.smallestNode = (0 : Fin 1) := by
  apply Fin.ext
  have h := P.smallestNode.isLt
  omega

private theorem oneScale_reference_eventually (P : FreePath singleFreeSignature) {u : ℝ}
    (hu : P.start < u) :
    (fun t : ℝ => P.referenceLog 0 t) =ᶠ[𝓝 u] Real.exp := by
  filter_upwards [Ioi_mem_nhds hu] with t ht
  have h := P.smallest_log t ht
  simpa [oneScale_smallestNode P] using h

private theorem oneScale_reference_value (P : FreePath singleFreeSignature) {u : ℝ}
    (hu : P.start < u) : P.referenceLog 0 u = Real.exp u := by
  have h := P.smallest_log u hu
  simpa [oneScale_smallestNode P] using h

private theorem realJet_exp (r : ℕ) (u : ℝ) :
    realJet r (fun t : ℝ => (Real.exp t : ℂ)) u = (Real.exp u : ℂ) := by
  have hderiv : iteratedDeriv r Real.exp u = Real.exp u := by
    convert congrFun (iteratedDeriv_exp_const_mul r (1 : ℝ)) u using 1 <;> simp
  calc
    realJet r (fun t : ℝ => (Real.exp t : ℂ)) u =
        ((iteratedDeriv r Real.exp u : ℝ) : ℂ) :=
      Hilbert16.FlagPaths.realJet_ofReal (fun _ => Real.contDiff_exp) r u
    _ = (Real.exp u : ℂ) := by rw [hderiv]

private def expExp (z : ℂ) : ℂ := Complex.exp (Complex.exp z)

private theorem oneNode_later_sum_zero {α : Type*} [AddCommMonoid α] (f : Fin 1 → α) :
    ∑ i ∈ Finset.univ with (0 : Fin 1) < i, f i = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i hi
  have hlt : (0 : Fin 1) < i := (Finset.mem_filter.mp hi).2
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst i
  norm_num at hlt

private theorem oneNode_later_filtered_sum_zero {α : Type*} [AddCommMonoid α]
    (f : Fin 1 → α) :
    ∑ i ∈ Finset.univ.filter ((0 : Fin 1) < ·), f i = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i hi
  have hlt : (0 : Fin 1) < i := (Finset.mem_filter.mp hi).2
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst i
  norm_num at hlt

private theorem expExp_iteratedDeriv_bound (N r : ℕ) {z : ℂ} (hr : r ≤ N)
    (hu : 0 < z.re) :
    ‖iteratedDeriv r expExp z‖ ≤
      Real.exp ((Real.exp 1 + (N.factorial : ℝ) + 1) * Real.exp z.re) := by
  have hF : Differentiable ℂ expExp := by
    fun_prop [expExp]
  have hSphere : ∀ w ∈ Metric.sphere z 1,
      ‖expExp w‖ ≤ Real.exp (Real.exp 1 * Real.exp z.re) := by
    intro w hw
    have hdist : ‖w - z‖ = 1 := mem_sphere_iff_norm.mp hw
    have hRe : w.re ≤ z.re + 1 := by
      calc
        w.re = z.re + (w - z).re := by simp
        _ ≤ z.re + ‖w - z‖ := by linarith [Complex.re_le_norm (w - z)]
        _ = z.re + 1 := by rw [hdist]
    calc
      ‖expExp w‖ = Real.exp (Complex.exp w).re := by
        simp [expExp, Complex.norm_exp]
      _ ≤ Real.exp ‖Complex.exp w‖ :=
        Real.exp_le_exp.mpr (Complex.re_le_norm _)
      _ = Real.exp (Real.exp w.re) := by simp [Complex.norm_exp]
      _ ≤ Real.exp (Real.exp (z.re + 1)) :=
        Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hRe)
      _ = Real.exp (Real.exp 1 * Real.exp z.re) := by
        congr 1
        rw [Real.exp_add]
        ring
  have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    r (by norm_num : (0 : ℝ) < 1) hF.diffContOnCl hSphere
  have hfact : (r.factorial : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hr
  have hExpU : 1 ≤ Real.exp z.re := Real.one_le_exp hu.le
  have hAbsorb : (r.factorial : ℝ) ≤ Real.exp ((N.factorial : ℝ) * Real.exp z.re) := by
    have hx : (r.factorial : ℝ) ≤ (N.factorial : ℝ) * Real.exp z.re := by
      calc
        (r.factorial : ℝ) ≤ (N.factorial : ℝ) := hfact
        _ ≤ (N.factorial : ℝ) * Real.exp z.re := by
          exact le_mul_of_one_le_right (by positivity) hExpU
    have h := Real.add_one_le_exp ((N.factorial : ℝ) * Real.exp z.re)
    exact hx.trans (by linarith)
  have hmul :
      (r.factorial : ℝ) * Real.exp (Real.exp 1 * Real.exp z.re) ≤
        Real.exp (((N.factorial : ℝ) + Real.exp 1) * Real.exp z.re) := by
    calc
      (r.factorial : ℝ) * Real.exp (Real.exp 1 * Real.exp z.re) ≤
          Real.exp ((N.factorial : ℝ) * Real.exp z.re) *
            Real.exp (Real.exp 1 * Real.exp z.re) :=
        mul_le_mul_of_nonneg_right hAbsorb (Real.exp_nonneg _)
      _ = Real.exp (((N.factorial : ℝ) + Real.exp 1) * Real.exp z.re) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hExpMono :
      Real.exp (((N.factorial : ℝ) + Real.exp 1) * Real.exp z.re) ≤
        Real.exp ((Real.exp 1 + (N.factorial : ℝ) + 1) * Real.exp z.re) := by
    apply Real.exp_le_exp.mpr
    have hcoef : (N.factorial : ℝ) + Real.exp 1 ≤
        Real.exp 1 + (N.factorial : ℝ) + 1 := by linarith
    exact mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
  calc
    ‖iteratedDeriv r expExp z‖ ≤ (r.factorial : ℝ) *
        Real.exp (Real.exp 1 * Real.exp z.re) := by
      simpa [expExp] using hCauchy
    _ ≤ Real.exp (((N.factorial : ℝ) + Real.exp 1) * Real.exp z.re) := hmul
    _ ≤ Real.exp ((Real.exp 1 + (N.factorial : ℝ) + 1) * Real.exp z.re) := hExpMono

private theorem oneScale_room_start_lt {P : FreePath singleFreeSignature}
    (G : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : (G.room sign 0).start < u) : P.start < u := by
  have hstart : G.commonStart < u := by
    rw [← G.common_start sign 0]
    exact hu
  exact G.path_start.trans_lt hstart

private theorem oneScale_room_reference {P : FreePath singleFreeSignature}
    (G : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : (G.room sign 0).start < u) :
    P.referenceLog 0 u = Real.exp u :=
  oneScale_reference_value P (oneScale_room_start_lt G sign hu)

private theorem oneScale_local_expExp_jet
    {P : FreePath singleFreeSignature} (G : AngularGeometry P)
    (identity : ∀ sign z, z ∈ (G.room sign 0).domain → P.freeLog z 0 = Complex.exp z)
    (sign : Bool) (z : ℂ) (hz : z ∈ (G.room sign 0).domain) (r : ℕ) :
    realJet r (fun t : ℝ =>
      Complex.exp (P.freeLog ((t : ℂ) + Complex.I * z.im) 0)) z.re =
        iteratedDeriv r expExp z := by
  have hopen : IsOpen (G.room sign 0).domain := (G.room sign 0).isOpen_domain
  have hcenter : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have hline :
      {t : ℝ | (t : ℂ) + Complex.I * (z.im : ℂ) ∈ (G.room sign 0).domain} ∈
        𝓝 z.re := by
    apply (hopen.preimage (Complex.continuous_ofReal.add continuous_const)).mem_nhds
    change (z.re : ℂ) + Complex.I * (z.im : ℂ) ∈ (G.room sign 0).domain
    rw [hcenter]
    exact hz
  have heq :
      (fun t : ℝ => Complex.exp (P.freeLog ((t : ℂ) + Complex.I * (z.im : ℂ)) 0)) =ᶠ[𝓝 z.re]
        (fun t : ℝ => expExp ((t : ℂ) + Complex.I * (z.im : ℂ))) := by
    filter_upwards [hline] with t ht
    rw [identity sign _ ht]
    rfl
  have hjet :
      realJet r (fun t : ℝ => Complex.exp (P.freeLog ((t : ℂ) + Complex.I * (z.im : ℂ)) 0)) z.re =
        realJet r (fun t : ℝ => expExp ((t : ℂ) + Complex.I * (z.im : ℂ))) z.re := by
    rw [Hilbert16.FlagPaths.realJet_eq_iteratedDeriv,
      Hilbert16.FlagPaths.realJet_eq_iteratedDeriv]
    exact heq.iteratedDeriv_eq r
  have hFglobal : Differentiable ℂ expExp := by fun_prop [expExp]
  have hF : DifferentiableOn ℂ expExp univ := by
    intro w hw
    exact (hFglobal w).differentiableWithinAt
  have hlineJet := Hilbert16.FlagPaths.iteratedDeriv_horizontal
    (F := expExp) (U := univ) isOpen_univ hF z.im
    (u := z.re) (by simp) r
  calc
    realJet r (fun t : ℝ => Complex.exp
        (P.freeLog ((t : ℂ) + Complex.I * (z.im : ℂ)) 0)) z.re =
      realJet r (fun t : ℝ => expExp ((t : ℂ) + Complex.I * (z.im : ℂ))) z.re := hjet
    _ = iteratedDeriv r expExp z := by
      rw [Hilbert16.FlagPaths.realJet_eq_iteratedDeriv]
      simpa [expExp, hcenter] using hlineJet

theorem one_scale_geometry_completion_proof : OneScaleGeometryCompletionStatement := by
  intro P G identity N weight hweight
  let baseConstant : ℝ := Real.exp 1 + (N.factorial : ℝ) + 1
  let C : ℝ := max G.constant baseConstant
  have hGC : G.constant ≤ C := le_max_left _ _
  have hbaseC : baseConstant ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity : 0 < baseConstant) hbaseC
  have hbase_ge1 : 1 ≤ baseConstant := by
    dsimp [baseConstant]
    nlinarith [Real.exp_nonneg (1 : ℝ), (Nat.cast_nonneg N.factorial : (N.factorial : ℝ) ≥ 0)]
  have hCge1 : 1 ≤ C := hbase_ge1.trans hbaseC
  let Q : AngularGeometry P :=
    { G with
      sideWeight := weight
      sideWeight_positive := lt_of_lt_of_le G.sideWeight_positive hweight
      sideWeight_large := G.sideWeight_large.trans hweight
      dependency_dominance := by
        intro r j hcoeff hzero
        exact (G.dependency_dominance r j hcoeff hzero).trans hweight
      constant := C
      constant_positive := hCpos
      jetOrder := N
      real_rate_bounds := by
        intro sign j i u hu
        have href := G.reference_positive sign j i u hu
        have href0 : 0 ≤ P.referenceLog i u := le_trans (by norm_num) href.le
        have h := G.real_rate_bounds sign j i u hu
        refine ⟨?_, ?_⟩
        · exact (div_le_div_of_nonneg_left (a := P.referenceLog i u)
            (b := C) (c := G.constant) href0 G.constant_positive hGC).trans h.1
        · have hlog : 0 ≤ Real.log (P.referenceLog i u) := Real.log_nonneg href.le
          have hfac : 0 ≤ (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by
            positivity
          have hnum : G.constant * P.referenceLog i u *
              (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower ≤
                C * P.referenceLog i u *
                  (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by
            calc
              G.constant * P.referenceLog i u *
                  (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower =
                G.constant * (P.referenceLog i u *
                  (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) := by ring
              _ ≤ C * (P.referenceLog i u *
                  (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) :=
                mul_le_mul_of_nonneg_right hGC (mul_nonneg href0 hfac)
              _ = C * P.referenceLog i u *
                  (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by ring
          exact h.2.trans hnum
      real_gap_bounds := by
        intro sign j i l u hil hu
        omega
      relative_gap_speed := by
        intro sign j i h u hu
        omega
      reference_jet_bounds := by
        intro sign j i r u hr hrN hu
        have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
        have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        subst j
        subst i
        have hstart := oneScale_room_start_lt G sign hu
        have hRefEq := oneScale_reference_eventually P hstart
        have href := oneScale_room_reference G sign hu
        have hjetC :
            realJet r (fun v : ℝ => (P.referenceLog 0 v : ℂ)) u =
              realJet r (fun v : ℝ => (Real.exp v : ℂ)) u := by
          have heqC :
              (fun v : ℝ => (P.referenceLog 0 v : ℂ)) =ᶠ[𝓝 u]
                (fun v : ℝ => (Real.exp v : ℂ)) := by
            filter_upwards [hRefEq] with v hv
            exact congrArg (fun x : ℝ => (x : ℂ)) hv
          rw [Hilbert16.FlagPaths.realJet_eq_iteratedDeriv,
            Hilbert16.FlagPaths.realJet_eq_iteratedDeriv]
          exact heqC.iteratedDeriv_eq r
        have hjet := calc
          realJet r (fun v : ℝ => (P.referenceLog 0 v : ℂ)) u =
              realJet r (fun v : ℝ => (Real.exp v : ℂ)) u := hjetC
          _ = (Real.exp u : ℂ) := realJet_exp r u
        have hRefPos := G.reference_positive sign 0 0 u hu
        have hlog : 0 ≤ Real.log (P.referenceLog 0 u) := Real.log_nonneg hRefPos.le
        have hfac : 1 ≤ (1 + Real.log (P.referenceLog 0 u)) ^ G.polylogPower :=
          one_le_pow₀ (by linarith)
        calc
          ‖realJet r (fun v : ℝ => (P.referenceLog 0 v : ℂ)) u‖ =
              P.referenceLog 0 u := by rw [hjet, href]; simp
          _ ≤ C * P.referenceLog 0 u *
                (1 + Real.log (P.referenceLog 0 u)) ^ G.polylogPower := by
            calc
              P.referenceLog 0 u = 1 * P.referenceLog 0 u := by ring
              _ ≤ (C * (1 + Real.log (P.referenceLog 0 u)) ^ G.polylogPower) *
                    P.referenceLog 0 u :=
                mul_le_mul_of_nonneg_right
                  (one_le_mul_of_one_le_of_one_le hCge1 hfac)
                  (by rw [href]; exact (Real.exp_pos u).le)
              _ = C * P.referenceLog 0 u *
                    (1 + Real.log (P.referenceLog 0 u)) ^ G.polylogPower := by ring
      gap_jet_bounds := by
        intro sign j i l r hil hr hrN hu
        omega
      angular_width := by
        intro sign j z hz
        exact (G.angular_width sign j z hz).trans
          (div_le_div_of_nonneg_right hGC
            (G.rates_positive sign j z.re hz.1).le)
      free_path_jets := by
        intro sign j l r z hjl hr hz
        have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
        have hl : l = (0 : Fin 1) := Subsingleton.elim _ _
        subst j
        subst l
        have hstart := oneScale_room_start_lt G sign hz.1
        have href := oneScale_room_reference G sign hz.1
        have hpos : 0 < z.re := by
          have hreference := G.reference_positive sign 0 0 z.re hz.1
          rw [href] at hreference
          by_contra hn
          have hle : z.re ≤ 0 := le_of_not_gt hn
          have he : Real.exp z.re ≤ 1 := by
            simpa using (Real.exp_le_exp.mpr hle)
          linarith
        have hbound := expExp_iteratedDeriv_bound N r hr (z := z) hpos
        have hjet := oneScale_local_expExp_jet G identity sign z hz r
        have hconst : baseConstant ≤ C := hbaseC
        have hrefcast : P.referenceLog (singleFreeSignature.freeNode (0 : Fin 1)) z.re =
            Real.exp z.re := by simpa [singleFreeSignature] using href
        rw [hjet, hrefcast]
        simpa [singleFreeSignature] using hbound.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hconst (Real.exp_nonneg z.re)))
      side_width_lower := by
        intro sign j u hu
        have hrate := G.rates_positive sign j u hu
        have href := G.reference_positive sign j j u hu
        have hbase : 0 < 1 + P.referenceLog j u := by linarith
        have hfactor : 0 < (1 + P.referenceLog j u) ^ G.bufferPower := by positivity
        have hdenOld : 0 < G.constant * P.rate j u *
            (1 + P.referenceLog j u) ^ G.bufferPower :=
          mul_pos (mul_pos G.constant_positive hrate) hfactor
        have hden : G.constant * P.rate j u *
            (1 + P.referenceLog j u) ^ G.bufferPower ≤
              C * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hGC hrate.le
          · exact hfactor.le
        exact (div_le_div_of_nonneg_left (by norm_num) hdenOld hden).trans
          (G.side_width_lower sign j u hu)
      collar_width_lower := by
        intro sign j u hu
        have hrate := G.rates_positive sign j u hu
        have hdenOld : 0 < G.constant * P.rate j u ^ 2 :=
          mul_pos G.constant_positive (sq_pos_of_pos hrate)
        have hden : G.constant * P.rate j u ^ 2 ≤ C * P.rate j u ^ 2 :=
          mul_le_mul_of_nonneg_right hGC (sq_nonneg _)
        exact (div_le_div_of_nonneg_left (G.epsilon_positive j).le hdenOld hden).trans
          (G.collar_width_lower sign j u hu)
      collar_width_upper := by
        intro sign j u hu
        have hnum : G.constant * G.epsilon j ≤ C * G.epsilon j :=
          mul_le_mul_of_nonneg_right hGC (G.epsilon_positive j).le
        exact (G.collar_width_upper sign j u hu).trans
          (div_le_div_of_nonneg_right hnum (sq_nonneg _))
      good_cost := by
        intro sign j z hz
        have hrate := G.rates_positive sign j z.re hz.1.1
        have hcost : 0 ≤ P.joinCost j z.re := by
          dsimp [FreePath.joinCost, FreePath.scale]
          positivity
        have hcostBound : G.constant * G.epsilon j * P.joinCost j z.re ≤
            C * G.epsilon j * P.joinCost j z.re := by
          calc
            G.constant * G.epsilon j * P.joinCost j z.re =
                (G.constant * G.epsilon j) * P.joinCost j z.re := by ring
            _ ≤ (C * G.epsilon j) * P.joinCost j z.re :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hGC (G.epsilon_positive j).le) hcost
            _ = C * G.epsilon j * P.joinCost j z.re := by ring
        exact (G.good_cost sign j z hz).trans
          hcostBound
      side_approximation := by
        intro sign j z hz
        have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
        subst j
        have hsum : (∑ i ∈ Finset.univ.filter ((0 : Fin 1) < ·),
            (G.determination sign 0).scale i z) = (0 : ℂ) :=
          oneNode_later_filtered_sum_zero _
        have hsum' : (∑ i ∈ Finset.univ with (0 : Fin 1) < i,
            (G.determination sign 0).scale i z) = (0 : ℂ) := oneNode_later_sum_zero _
        have hbar : (G.determination sign 0).barrier 0 weight G.sidePower z =
            (G.determination sign 0).barrier 0 G.sideWeight G.sidePower z := by
          unfold BandDetermination.barrier
          rw [hsum]
          ring
        rw [hbar]
        exact G.side_approximation sign 0 z hz
      side_buffer := by
        intro sign j z hz
        have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
        subst j
        have hsum : (∑ i ∈ Finset.univ.filter ((0 : Fin 1) < ·),
            ((G.determination sign 0).scale i z).re) = 0 := oneNode_later_filtered_sum_zero _
        have hsum' : (∑ i ∈ Finset.univ with (0 : Fin 1) < i,
            ((G.determination sign 0).scale i z).re) = 0 := oneNode_later_sum_zero _
        have hG := G.side_buffer sign 0 z hz
        have hu := hz.1.1
        have href := G.reference_positive sign 0 0 z.re hu
        have hpow : 0 < Real.rpow (P.referenceLog 0 z.re) (G.sidePower + 1) :=
          Real.rpow_pos_of_pos (by linarith) _
        have hden : 0 < G.constant * Real.rpow (P.referenceLog 0 z.re)
            (G.sidePower + 1) := mul_pos G.constant_positive hpow
        have hdenLe : G.constant * Real.rpow (P.referenceLog 0 z.re)
            (G.sidePower + 1) ≤ C * Real.rpow (P.referenceLog 0 z.re)
              (G.sidePower + 1) := mul_le_mul_of_nonneg_right hGC hpow.le
        have hG' : P.scale 0 z.re /
            (G.constant * Real.rpow (P.referenceLog 0 z.re) (G.sidePower + 1)) ≤
              ((G.determination sign 0).scale 0 z).re := by
          rw [hsum] at hG
          simpa only [mul_zero, zero_add] using hG
        rw [hsum]
        simp only [mul_zero, zero_add]
        exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) hden hdenLe).trans hG'
      later_ratio := by
        intro sign j i l z hji hil hz
        have hj : j.val = 0 := by omega
        have hi : i.val = 0 := by omega
        omega
      later_join_cost := by
        intro sign j i z hji hz
        have hj : j.val = 0 := by omega
        have hi : i.val = 0 := by omega
        omega
      exceptional_speed_bound := by
        intro sign j hj z hz
        omega
      exceptional_large_speed := by
        intro sign j hj u hu hlarge
        omega
      inward_buffer := by
        intro sign j z hz hside
        have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
        subst j
        have hsum : (∑ i ∈ Finset.univ.filter ((0 : Fin 1) < ·),
            ((G.determination sign 0).scale i z).re) = 0 := oneNode_later_filtered_sum_zero _
        have hsum' : (∑ i ∈ Finset.univ with (0 : Fin 1) < i,
            ((G.determination sign 0).scale i z).re) = 0 := oneNode_later_sum_zero _
        have hG := G.inward_buffer sign 0 z hz hside
        have href := G.reference_positive sign 0 0 z.re hz.1
        have hpow : 0 < Real.rpow (P.referenceLog 0 z.re) (G.sidePower + 1) :=
          Real.rpow_pos_of_pos (by linarith) _
        have hden : 0 < G.constant * Real.rpow (P.referenceLog 0 z.re)
            (G.sidePower + 1) := mul_pos G.constant_positive hpow
        have hdenLe : G.constant * Real.rpow (P.referenceLog 0 z.re)
            (G.sidePower + 1) ≤ C * Real.rpow (P.referenceLog 0 z.re)
              (G.sidePower + 1) := mul_le_mul_of_nonneg_right hGC hpow.le
        have hG' : P.scale 0 z.re /
            (G.constant * Real.rpow (P.referenceLog 0 z.re) (G.sidePower + 1)) ≤
              ((G.determination sign 0).scale 0 z).re := by
          rw [hsum] at hG
          simpa only [mul_zero, zero_add] using hG
        rw [hsum]
        simp only [mul_zero, zero_add]
        exact (div_le_div_of_nonneg_left (Real.exp_nonneg _) hden hdenLe).trans hG' }
  exact ⟨Q, rfl, rfl, ⟨by simpa [Q] using hGC, le_rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl⟩⟩

#print axioms Hilbert16.Blueprint.one_scale_geometry_completion_proof

end Hilbert16.Blueprint
