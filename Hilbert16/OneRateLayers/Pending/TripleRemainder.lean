import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.MixedLayers.Pending.PolydiscTaylor
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.TripleCoefficients
/-!
# Taylor remainder in three variables
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def tripleScale (ρ : Fin 3 → ℝ) : ComplexSpace 3 →L[ℂ] ComplexSpace 3 :=
  ContinuousLinearMap.pi fun i => (ρ i : ℂ) • ContinuousLinearMap.proj i

private theorem tripleScale_apply (ρ : Fin 3 → ℝ) (X : ComplexSpace 3) (i : Fin 3) :
    tripleScale ρ X i = (ρ i : ℂ) * X i := by
  simp [tripleScale]

private def tripleWordScale (ρ : Fin 3 → ℝ) (w : List (Fin 3)) : ℂ :=
  (w.map fun i => (ρ i : ℂ)).prod

private theorem tripleScale_jet (ρ : Fin 3 → ℝ) {f : ComplexSpace 3 → ℂ}
    (w : List (Fin 3)) :
    ∀ X, AnalyticAt ℂ f (tripleScale ρ X) →
      complexProfileJet w (fun Y => f (tripleScale ρ Y)) X =
        tripleWordScale ρ w * complexProfileJet w f (tripleScale ρ X) := by
  let A : Set (ComplexSpace 3) := {Z | AnalyticAt ℂ f Z}
  have hA : IsOpen A := by
    exact isOpen_analyticAt ℂ f
  have hfA : AnalyticOnNhd ℂ f A := fun _ hz => hz
  induction w with
  | nil =>
      intro X hX
      simp [tripleWordScale, complexProfileJet]
  | cons i w ih =>
      intro X hX
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
      rw [Hilbert16.AdditivePrimitives.coordDeriv,
        Hilbert16.AdditivePrimitives.coordDeriv]
      have hnear : {Y : ComplexSpace 3 | tripleScale ρ Y ∈ A} ∈ nhds X := by
        apply (tripleScale ρ).continuous.continuousAt.preimage_mem_nhds
        exact hA.mem_nhds hX
      have hEq : complexProfileJet w (fun Y => f (tripleScale ρ Y)) =ᶠ[nhds X]
          fun Y => tripleWordScale ρ w * complexProfileJet w f (tripleScale ρ Y) := by
        filter_upwards [hnear] with Y hY
        exact ih Y hY
      rw [hEq.fderiv_eq]
      have hJet : DifferentiableAt ℂ (complexProfileJet w f) (tripleScale ρ X) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hfA w _ hX).differentiableAt
      have hComp := hJet.hasFDerivAt.comp X (tripleScale ρ).hasFDerivAt
      have hCompDiff : DifferentiableAt ℂ (fun Y => complexProfileJet w f (tripleScale ρ Y)) X :=
        hComp.differentiableAt
      rw [fderiv_const_mul hCompDiff]
      have hchain : fderiv ℂ (fun Y => complexProfileJet w f (tripleScale ρ Y)) X =
          (fderiv ℂ (complexProfileJet w f) (tripleScale ρ X)).comp (tripleScale ρ) := by
        simpa only [Function.comp_def] using hComp.fderiv
      rw [hchain]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
      have hsingle : tripleScale ρ (Pi.single i (1 : ℂ)) =
          (ρ i : ℂ) • Pi.single i (1 : ℂ) := by
        ext j
        by_cases hji : j = i
        · subst j
          simp [tripleScale_apply, Pi.single_apply]
        · simp [tripleScale_apply, Pi.single_apply, hji]
      rw [hsingle, map_smul]
      simp [tripleWordScale, complexProfileJet,
        List.map_cons, List.prod_cons, smul_eq_mul]
      ring

private theorem tripleScale_coefficient (ρ : Fin 3 → ℝ) {f : ComplexSpace 3 → ℂ}
    (hf0 : AnalyticAt ℂ f 0) (α : Fin 3 → ℕ) :
    tripleCoefficient (fun X => f (tripleScale ρ X)) α =
      tripleCoefficient f α * ∏ i, (ρ i : ℂ) ^ α i := by
  let w := (List.finRange 3).flatMap fun i => List.replicate (α i) i
  have hzero : tripleScale ρ 0 = 0 := by
    ext i
    simp [tripleScale_apply]
  have hJet := tripleScale_jet ρ w 0 (by simpa only [hzero] using hf0)
  have hword : tripleWordScale ρ w = ∏ i, (ρ i : ℂ) ^ α i := by
    rw [Fin.prod_univ_three]
    simp [w, tripleWordScale, List.finRange_succ_last, List.flatMap_append,
      List.flatMap_map, List.map_flatMap, List.prod_append, List.prod_replicate]
    ring
  simp only [tripleCoefficient]
  rw [hzero] at hJet
  rw [hJet, hword]
  simp only [div_eq_mul_inv]
  ring

private theorem tripleCoefficient_scaled_norm_le {f : ComplexSpace 3 → ℂ}
    {U : Set (ComplexSpace 3)} {ρ : Fin 3 → ℝ} {M : ℝ}
    (hr : ∀ i, 0 < ρ i) (hf : AnalyticOnNhd ℂ f U)
    (hU : ∀ y : ComplexSpace 3, (∀ i, ‖y i‖ ≤ ρ i) → y ∈ U)
    (hM : ∀ y : ComplexSpace 3, (∀ i, ‖y i‖ ≤ ρ i) → ‖f y‖ ≤ M)
    (α : Fin 3 → ℕ) :
    ‖tripleCoefficient f α * ∏ i, (ρ i : ℂ) ^ α i‖ ≤ M := by
  let T := tripleScale ρ
  let V : Set (ComplexSpace 3) := T ⁻¹' U
  let g : ComplexSpace 3 → ℂ := fun X => f (T X)
  have hV : ∀ X : ComplexSpace 3, (∀ i, ‖X i‖ ≤ 1) → X ∈ V := by
    intro X hX
    change T X ∈ U
    apply hU
    intro i
    rw [tripleScale_apply]
    calc
      ‖(ρ i : ℂ) * X i‖ = ρ i * ‖X i‖ := by simp [abs_of_pos (hr i)]
      _ ≤ ρ i := by
        simpa using mul_le_mul_of_nonneg_left (hX i) (le_of_lt (hr i))
  have hM' : ∀ X : ComplexSpace 3, (∀ i, ‖X i‖ ≤ 1) → ‖g X‖ ≤ M := by
    intro X hX
    exact hM (T X) (by
      intro i
      rw [tripleScale_apply]
      calc
        ‖(ρ i : ℂ) * X i‖ = ρ i * ‖X i‖ := by simp [abs_of_pos (hr i)]
        _ ≤ ρ i := by
          simpa using mul_le_mul_of_nonneg_left (hX i) (le_of_lt (hr i)))
  have hg : AnalyticOnNhd ℂ g V := by
    intro X hX
    have hfX : AnalyticAt ℂ f (T X) := hf (T X) hX
    exact hfX.comp (T.analyticAt X)
  have hf0 : AnalyticAt ℂ f 0 := by
    apply hf 0
    apply hU
    intro i
    simpa using (hr i).le
  have hcoef := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    hg (c := 0) (r := fun _ : Fin 3 => (1 : ℝ))
    (fun _ => by norm_num)
    (fun X hX => hV X (by
      intro i
      simpa using hX i))
    (fun X hX => hM' X (by
      intro i
      simpa using hX i)) α
  have hcoef' : tripleCoefficient g α =
      tripleCoefficient f α * ∏ i, (ρ i : ℂ) ^ α i := by
    simpa [g, T] using tripleScale_coefficient ρ hf0 α
  have hcoef'' : ‖tripleCoefficient g α‖ ≤ M := by
    simpa [tripleCoefficient] using hcoef
  rw [hcoef'] at hcoef''
  exact hcoef''

private def tripleIndexProdEquiv : (ℕ × ℕ × ℕ) ≃ (Fin 3 → ℕ) where
  toFun p i := if i.val = 0 then p.1 else if i.val = 1 then p.2.1 else p.2.2
  invFun α := (α 0, α 1, α 2)
  left_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl
  right_inv α := by
    funext i
    fin_cases i <;> simp

private theorem tripleIndexProdEquiv_monomial (x : Fin 3 → ℝ)
    (p : ℕ × ℕ × ℕ) :
    ∏ i, x i ^ (tripleIndexProdEquiv p) i =
      x 0 ^ p.1 * (x 1 ^ p.2.1 * x 2 ^ p.2.2) := by
  rw [Fin.prod_univ_three]
  have h0 : (tripleIndexProdEquiv p) 0 = p.1 := by
    simp [tripleIndexProdEquiv]
  have h1 : (tripleIndexProdEquiv p) 1 = p.2.1 := by
    simp [tripleIndexProdEquiv]
  have h2 : (tripleIndexProdEquiv p) 2 = p.2.2 := by
    simp [tripleIndexProdEquiv]
  rw [h0, h1, h2]
  ring

private theorem tripleGeomSummable (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i < 1) : Summable (fun α : Fin 3 → ℕ => ∏ i, x i ^ α i) := by
  have hg (i : Fin 3) : Summable (fun n : ℕ => x i ^ n) :=
    summable_geometric_of_lt_one (hx0 i) (hx1 i)
  have hnorm (i : Fin 3) : Summable (fun n : ℕ => ‖x i ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hx0 i) _)] using (hg i).norm
  have h12 : Summable (fun p : ℕ × ℕ => x 1 ^ p.1 * x 2 ^ p.2) :=
    summable_mul_of_summable_norm (hnorm 1) (hnorm 2)
  have hprod : Summable
      (fun p : ℕ × (ℕ × ℕ) => x 0 ^ p.1 * (x 1 ^ p.2.1 * x 2 ^ p.2.2)) :=
    summable_mul_of_summable_norm (hnorm 0) h12.norm
  let e := tripleIndexProdEquiv
  have heq : (fun α : Fin 3 → ℕ => ∏ i, x i ^ α i) =
      (fun p : ℕ × (ℕ × ℕ) => x 0 ^ p.1 * (x 1 ^ p.2.1 * x 2 ^ p.2.2)) ∘ e.symm := by
    funext α
    change ∏ i, x i ^ α i = x 0 ^ (e.symm α).1 *
      (x 1 ^ (e.symm α).2.1 * x 2 ^ (e.symm α).2.2)
    calc
      ∏ i, x i ^ α i = ∏ i, x i ^ (e (e.symm α)) i := by rw [e.apply_symm_apply]
      _ = x 0 ^ (e.symm α).1 * (x 1 ^ (e.symm α).2.1 * x 2 ^ (e.symm α).2.2) :=
        tripleIndexProdEquiv_monomial x (e.symm α)
  rw [heq]
  exact ((Equiv.hasSum_iff e.symm).mpr hprod.hasSum).summable

private theorem tsum_geometric_tail {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑' n : ℕ, (if N ≤ n then q ^ n else 0) = q ^ N * (1 - q)⁻¹ := by
  have hgeom : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
  let S : Set ℕ := {n | n ∉ Finset.range N}
  let e := notMemRangeEquiv N
  have hsub : (∑' n : ℕ, (if N ≤ n then q ^ n else 0)) =
      ∑' n : S, q ^ (n : ℕ) := by
    rw [tsum_subtype]
    congr 1
    funext n
    simp [Set.indicator_apply, S, Finset.mem_range, Nat.not_lt]
  have hreindex : (∑' n : S, q ^ (n : ℕ)) = ∑' m : ℕ, q ^ ((e.symm m : S) : ℕ) := by
    symm
    exact e.symm.tsum_eq (fun n : S => q ^ (n : ℕ))
  have hshift : (∑' m : ℕ, q ^ ((e.symm m : S) : ℕ)) = q ^ N * (1 - q)⁻¹ := by
    rw [show (fun m : ℕ => q ^ ((e.symm m : S) : ℕ)) =
        (fun m => q ^ (m + N)) by
          funext m
          simp [e, notMemRangeEquiv]]
    calc
      (∑' m : ℕ, q ^ (m + N)) = ∑' m : ℕ, q ^ N * q ^ m := by
        congr 1
        funext m
        rw [pow_add, mul_comm]
      _ = q ^ N * ∑' m : ℕ, q ^ m := tsum_mul_left
      _ = q ^ N * (1 - q)⁻¹ := by
        rw [tsum_geometric_of_lt_one hq0 hq1]
  rw [hsub, hreindex, hshift]

private theorem sum_antidiagonal_monomials_le_pow {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, x ^ p.1 * y ^ p.2 ≤ (x + y) ^ n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) ≤
        ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hchooseNat : 1 ≤ n.choose k := Nat.succ_le_iff.mpr (Nat.choose_pos hk')
      have hchoose : (1 : ℝ) ≤ (n.choose k : ℝ) := by exact_mod_cast hchooseNat
      have hnonneg : 0 ≤ x ^ k * y ^ (n - k) :=
        mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)
      calc
        x ^ k * y ^ (n - k) = x ^ k * y ^ (n - k) * 1 := by ring
        _ ≤ x ^ k * y ^ (n - k) * (n.choose k : ℝ) :=
          mul_le_mul_of_nonneg_left hchoose hnonneg
    _ = (x + y) ^ n := by simpa [mul_comm, mul_left_comm, mul_assoc] using (add_pow x y n).symm

set_option maxHeartbeats 1000000 in
private theorem tsum_pair_degree_tail {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1 / 2) (N : ℕ) :
    ∑' p : ℕ × ℕ, (if N ≤ p.1 + p.2 then x ^ p.1 * y ^ p.2 else 0) ≤
      2 * (x + y) ^ N := by
  let f : ℕ × ℕ → ℝ := fun p =>
    if N ≤ p.1 + p.2 then x ^ p.1 * y ^ p.2 else 0
  have hgx : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_lt_one hx (by linarith)
  have hgy : Summable (fun n : ℕ => y ^ n) := summable_geometric_of_lt_one hy (by linarith)
  have hnx : Summable (fun n : ℕ => ‖x ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx _)] using hgx.norm
  have hny : Summable (fun n : ℕ => ‖y ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy _)] using hgy.norm
  have hbase : Summable (fun p : ℕ × ℕ => x ^ p.1 * y ^ p.2) :=
    summable_mul_of_summable_norm hnx hny
  have hnonneg : ∀ p, 0 ≤ f p := by
    intro p
    dsimp [f]
    split_ifs <;> positivity
  have hle : ∀ p, f p ≤ x ^ p.1 * y ^ p.2 := by
    intro p
    dsimp [f]
    split_ifs with hp
    · exact le_rfl
    · positivity
  have hf : Summable f := Summable.of_nonneg_of_le hnonneg hle hbase
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hSigma : Summable (fun z : Σ n : ℕ, Finset.antidiagonal n => f (e z)) :=
    e.summable_iff.symm.mp hf
  have hGrouped : (∑' p : ℕ × ℕ, f p) =
      ∑' n : ℕ, if N ≤ n then ∑ p ∈ Finset.antidiagonal n,
        x ^ p.1 * y ^ p.2 else 0 := by
    calc
      (∑' p : ℕ × ℕ, f p) = ∑' z : Σ n : ℕ, Finset.antidiagonal n, f (e z) := by
        rw [← e.tsum_eq]
      _ = ∑' n : ℕ, ∑' p : Finset.antidiagonal n, f (e ⟨n, p⟩) :=
        Summable.tsum_sigma hSigma
      _ = ∑' n : ℕ, if N ≤ n then ∑ p ∈ Finset.antidiagonal n,
          x ^ p.1 * y ^ p.2 else 0 := by
        congr 1
        funext n
        by_cases hn : N ≤ n
        · simp only [if_pos hn]
          have hfinite :
              (∑' p : Finset.antidiagonal n, f (e ⟨n, p⟩)) =
                ∑ p ∈ Finset.antidiagonal n, x ^ p.1 * y ^ p.2 := by
            calc
              (∑' p : Finset.antidiagonal n, f (e ⟨n, p⟩)) =
                  ∑' p : Finset.antidiagonal n, x ^ p.1.1 * y ^ p.1.2 := by
                apply tsum_congr
                intro p
                have hp : p.1.1 + p.1.2 = n := Finset.mem_antidiagonal.mp p.2
                change (if N ≤ p.1.1 + p.1.2 then x ^ p.1.1 * y ^ p.1.2 else 0) = _
                rw [hp]
                simp [hn]
              _ = ∑ p ∈ Finset.antidiagonal n, x ^ p.1 * y ^ p.2 := by
                rw [tsum_fintype (L := .unconditional _)]
                simpa using (Finset.sum_coe_sort (s := Finset.antidiagonal n)
                  (fun p : ℕ × ℕ => x ^ p.1 * y ^ p.2))
          exact hfinite
        · have hfinite : ∀ p : Finset.antidiagonal n, f (e ⟨n, p⟩) = 0 := by
            intro p
            have hp : p.1.1 + p.1.2 = n := Finset.mem_antidiagonal.mp p.2
            change (if N ≤ p.1.1 + p.1.2 then x ^ p.1.1 * y ^ p.1.2 else 0) = 0
            rw [hp]
            simp [hn]
          simp [hfinite, hn]
  have hq0 : 0 ≤ x + y := add_nonneg hx hy
  have hq1 : x + y < 1 := lt_of_le_of_lt hxy (by norm_num)
  have hgeom : Summable (fun n : ℕ => (x + y) ^ n) := summable_geometric_of_lt_one hq0 hq1
  have hgeomTail : Summable (fun n : ℕ => if N ≤ n then (x + y) ^ n else 0) :=
    Summable.of_nonneg_of_le
      (fun n => by
        split_ifs with hn
        · exact pow_nonneg hq0 _
        · exact le_rfl)
      (fun n => by
        split_ifs with hn
        · exact le_rfl
        · exact pow_nonneg hq0 _) hgeom
  have htailBound : ∀ n : ℕ,
      (if N ≤ n then ∑ p ∈ Finset.antidiagonal n, x ^ p.1 * y ^ p.2 else 0) ≤
        if N ≤ n then (x + y) ^ n else 0 := by
    intro n
    split_ifs with hn
    · exact sum_antidiagonal_monomials_le_pow hx hy n
    · simp
  have hGroupedNonneg : ∀ n : ℕ,
      0 ≤ (if N ≤ n then ∑ p ∈ Finset.antidiagonal n, x ^ p.1 * y ^ p.2 else 0) := by
    intro n
    split_ifs with hn
    · exact Finset.sum_nonneg fun p hp =>
        mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)
    · exact le_rfl
  have hGroupedSummable : Summable (fun n : ℕ =>
      if N ≤ n then ∑ p ∈ Finset.antidiagonal n, x ^ p.1 * y ^ p.2 else 0) :=
    hgeomTail.of_nonneg_of_le hGroupedNonneg htailBound
  have hGroupedBound := hGroupedSummable.tsum_le_tsum htailBound hgeomTail
  rw [hGrouped]
  calc
    (∑' n : ℕ,
        if N ≤ n then ∑ p ∈ Finset.antidiagonal n, x ^ p.1 * y ^ p.2 else 0) ≤
      ∑' n : ℕ, if N ≤ n then (x + y) ^ n else 0 := hGroupedBound
    _ = (x + y) ^ N * (1 - (x + y))⁻¹ :=
      tsum_geometric_tail hq0 hq1 N
    _ ≤ 2 * (x + y) ^ N := by
      have hden : (1 - (x + y))⁻¹ ≤ 2 := by
        have hpos : 0 < 1 - (x + y) := by linarith
        have hhalf : (1 : ℝ) / 2 ≤ 1 - (x + y) := by linarith
        calc
          (1 - (x + y))⁻¹ = 1 / (1 - (x + y)) := by rw [one_div]
          _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hhalf
          _ = 2 := by norm_num
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hden (pow_nonneg hq0 N)

private theorem triple_first_geometric_tail (x : Fin 3 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : x 0 + x 1 ≤ 1 / 2) (hz : x 2 ≤ 1 / 2)
    (N : ℕ) :
    ∑' α : Fin 3 → ℕ,
      (if N ≤ α 0 + α 1 then ∏ i, x i ^ α i else 0) ≤
        4 * (x 0 + x 1) ^ N := by
  let P : ℕ × ℕ → ℝ := fun p =>
    if N ≤ p.1 + p.2 then x 0 ^ p.1 * x 1 ^ p.2 else 0
  let G : ℕ → ℝ := fun m => x 2 ^ m
  have hx0lt : x 0 < 1 := by nlinarith [hx 1, hs]
  have hx1lt : x 1 < 1 := by nlinarith [hx 0, hs]
  have hgeom0 : Summable (fun n : ℕ => x 0 ^ n) :=
    summable_geometric_of_lt_one (hx 0) hx0lt
  have hgeom1 : Summable (fun n : ℕ => x 1 ^ n) :=
    summable_geometric_of_lt_one (hx 1) hx1lt
  have hgeom2 : Summable G :=
    summable_geometric_of_lt_one (hx 2) (by linarith [hz])
  have hnorm0 : Summable (fun n : ℕ => ‖x 0 ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hx 0) _)] using hgeom0.norm
  have hnorm1 : Summable (fun n : ℕ => ‖x 1 ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hx 1) _)] using hgeom1.norm
  have hbase : Summable (fun p : ℕ × ℕ => x 0 ^ p.1 * x 1 ^ p.2) :=
    summable_mul_of_summable_norm hnorm0 hnorm1
  have hPnonneg : ∀ p, 0 ≤ P p := by
    intro p
    dsimp [P]
    split_ifs with hp
    · exact mul_nonneg (pow_nonneg (hx 0) _) (pow_nonneg (hx 1) _)
    · exact le_rfl
  have hPle : ∀ p, P p ≤ x 0 ^ p.1 * x 1 ^ p.2 := by
    intro p
    dsimp [P]
    split_ifs with hp
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg (hx 0) _) (pow_nonneg (hx 1) _)
  have hPsummable : Summable P := Summable.of_nonneg_of_le hPnonneg hPle hbase
  have hProduct : Summable (fun p : (ℕ × ℕ) × ℕ => P p.1 * G p.2) :=
    summable_mul_of_summable_norm hPsummable.norm hgeom2.norm
  let E : ((ℕ × ℕ) × ℕ) ≃ (Fin 3 → ℕ) :=
    (Equiv.prodAssoc ℕ ℕ ℕ).trans tripleIndexProdEquiv
  have hterm (p : (ℕ × ℕ) × ℕ) :
      (if N ≤ E p 0 + E p 1 then ∏ i, x i ^ E p i else 0) = P p.1 * G p.2 := by
    have h0 : E p 0 = p.1.1 := by simp [E, tripleIndexProdEquiv]
    have h1 : E p 1 = p.1.2 := by simp [E, tripleIndexProdEquiv]
    have h2 : E p 2 = p.2 := by simp [E, tripleIndexProdEquiv]
    rw [Fin.prod_univ_three, h0, h1, h2]
    simp [P, G, h0, h1, h2, mul_assoc]
  have hsum' := E.symm.hasSum_iff.2 hProduct.hasSum
  have hAlpha :
      ∑' α : Fin 3 → ℕ, (if N ≤ α 0 + α 1 then ∏ i, x i ^ α i else 0) =
        ∑' p : (ℕ × ℕ) × ℕ, P p.1 * G p.2 := by
    calc
      _ = ∑' α : Fin 3 → ℕ, P (E.symm α).1 * G (E.symm α).2 := by
        apply tsum_congr
        intro α
        calc
          (if N ≤ α 0 + α 1 then ∏ i, x i ^ α i else 0) =
              (if N ≤ (E (E.symm α)) 0 + (E (E.symm α)) 1 then
                (∏ i, x i ^ (E (E.symm α) i)) else 0) := by
                  rw [E.apply_symm_apply]
          _ = P (E.symm α).1 * G (E.symm α).2 := hterm (E.symm α)
      _ = ∑' p : (ℕ × ℕ) × ℕ, P p.1 * G p.2 := by
        simpa only [Function.comp_apply] using hsum'.tsum_eq
  have hfactor : (∑' p : (ℕ × ℕ) × ℕ, P p.1 * G p.2) =
      (∑' p : ℕ × ℕ, P p) * ∑' m : ℕ, G m :=
    (hPsummable.tsum_mul_tsum hgeom2 hProduct).symm
  have hPbound : (∑' p : ℕ × ℕ, P p) ≤ 2 * (x 0 + x 1) ^ N := by
    simpa [P] using tsum_pair_degree_tail (hx 0) (hx 1) hs N
  have hGsum : (∑' m : ℕ, G m) = (1 - x 2)⁻¹ := by
    simpa [G] using tsum_geometric_of_lt_one (hx 2) (by linarith [hz])
  have hGbound : (∑' m : ℕ, G m) ≤ 2 := by
    rw [hGsum]
    have hhalf : (1 : ℝ) / 2 ≤ 1 - x 2 := by linarith
    calc
      (1 - x 2)⁻¹ = 1 / (1 - x 2) := by rw [one_div]
      _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hhalf
      _ = 2 := by norm_num
  calc
    _ = (∑' p : ℕ × ℕ, P p) * ∑' m : ℕ, G m := hAlpha.trans hfactor
    _ ≤ (2 * (x 0 + x 1) ^ N) * ∑' m : ℕ, G m :=
      mul_le_mul_of_nonneg_right hPbound (tsum_nonneg fun m => pow_nonneg (hx 2) _)
    _ ≤ (2 * (x 0 + x 1) ^ N) * 2 :=
      mul_le_mul_of_nonneg_left hGbound
        (mul_nonneg (by norm_num) (pow_nonneg (add_nonneg (hx 0) (hx 1)) _))
    _ = 4 * (x 0 + x 1) ^ N := by ring

set_option maxHeartbeats 1000000 in
private theorem triple_last_geometric_tail (x : Fin 3 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : x 0 + x 1 ≤ 1 / 2) (hz : x 2 ≤ 1 / 2)
    (J : ℕ) :
    ∑' α : Fin 3 → ℕ,
      (if J ≤ α 2 then ∏ i, x i ^ α i else 0) ≤ 8 * (x 2) ^ J := by
  let P : ℕ × ℕ → ℝ := fun p => x 0 ^ p.1 * x 1 ^ p.2
  let G : ℕ → ℝ := fun m => if J ≤ m then x 2 ^ m else 0
  have hx0lt : x 0 < 1 := by nlinarith [hx 1, hs]
  have hx1lt : x 1 < 1 := by nlinarith [hx 0, hs]
  have hx2lt : x 2 < 1 := by linarith [hz]
  have hgeom0 : Summable (fun n : ℕ => x 0 ^ n) :=
    summable_geometric_of_lt_one (hx 0) hx0lt
  have hgeom1 : Summable (fun n : ℕ => x 1 ^ n) :=
    summable_geometric_of_lt_one (hx 1) hx1lt
  have hgeom2 : Summable (fun n : ℕ => x 2 ^ n) :=
    summable_geometric_of_lt_one (hx 2) hx2lt
  have hnorm0 : Summable (fun n : ℕ => ‖x 0 ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hx 0) _)] using hgeom0.norm
  have hnorm1 : Summable (fun n : ℕ => ‖x 1 ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hx 1) _)] using hgeom1.norm
  have hnorm2 : Summable (fun n : ℕ => ‖x 2 ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hx 2) _)] using hgeom2.norm
  have hbase : Summable P :=
    summable_mul_of_summable_norm hnorm0 hnorm1
  have hGnonneg : ∀ m, 0 ≤ G m := by
    intro m
    dsimp [G]
    split_ifs with hm
    · exact pow_nonneg (hx 2) _
    · exact le_rfl
  have hGle : ∀ m, G m ≤ x 2 ^ m := by
    intro m
    dsimp [G]
    split_ifs with hm
    · exact le_rfl
    · exact pow_nonneg (hx 2) _
  have hG : Summable G := Summable.of_nonneg_of_le hGnonneg hGle hgeom2
  have hProduct : Summable (fun p : (ℕ × ℕ) × ℕ => P p.1 * G p.2) :=
    summable_mul_of_summable_norm hbase.norm hG.norm
  let E : ((ℕ × ℕ) × ℕ) ≃ (Fin 3 → ℕ) :=
    (Equiv.prodAssoc ℕ ℕ ℕ).trans tripleIndexProdEquiv
  have hterm (p : (ℕ × ℕ) × ℕ) :
      (if J ≤ E p 2 then ∏ i, x i ^ E p i else 0) = P p.1 * G p.2 := by
    have h0 : E p 0 = p.1.1 := by simp [E, tripleIndexProdEquiv]
    have h1 : E p 1 = p.1.2 := by simp [E, tripleIndexProdEquiv]
    have h2 : E p 2 = p.2 := by simp [E, tripleIndexProdEquiv]
    rw [Fin.prod_univ_three, h0, h1, h2]
    simp [P, G, h0, h1, h2, mul_assoc]
  have hsum' := E.symm.hasSum_iff.2 hProduct.hasSum
  have hAlpha :
      ∑' α : Fin 3 → ℕ, (if J ≤ α 2 then ∏ i, x i ^ α i else 0) =
        ∑' p : (ℕ × ℕ) × ℕ, P p.1 * G p.2 := by
    calc
      _ = ∑' α : Fin 3 → ℕ, P (E.symm α).1 * G (E.symm α).2 := by
        apply tsum_congr
        intro α
        calc
          (if J ≤ α 2 then ∏ i, x i ^ α i else 0) =
              (if J ≤ (E (E.symm α)) 2 then
                (∏ i, x i ^ (E (E.symm α) i)) else 0) := by rw [E.apply_symm_apply]
          _ = P (E.symm α).1 * G (E.symm α).2 := hterm (E.symm α)
      _ = ∑' p : (ℕ × ℕ) × ℕ, P p.1 * G p.2 := by
        simpa only [Function.comp_apply] using hsum'.tsum_eq
  have hPsum : (∑' p : ℕ × ℕ, P p) =
      (∑' a : ℕ, x 0 ^ a) * ∑' b : ℕ, x 1 ^ b :=
    (hgeom0.tsum_mul_tsum hgeom1 hbase).symm
  have hInv0 : (1 - x 0)⁻¹ ≤ 2 := by
    have hhalf : (1 : ℝ) / 2 ≤ 1 - x 0 := by linarith [hs, hx 1]
    calc
      (1 - x 0)⁻¹ = 1 / (1 - x 0) := by rw [one_div]
      _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hhalf
      _ = 2 := by norm_num
  have hInv1 : (1 - x 1)⁻¹ ≤ 2 := by
    have hhalf : (1 : ℝ) / 2 ≤ 1 - x 1 := by linarith [hs, hx 0]
    calc
      (1 - x 1)⁻¹ = 1 / (1 - x 1) := by rw [one_div]
      _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hhalf
      _ = 2 := by norm_num
  have hPsumBound : (∑' p : ℕ × ℕ, P p) ≤ 4 := by
    rw [hPsum, tsum_geometric_of_lt_one (hx 0) hx0lt,
      tsum_geometric_of_lt_one (hx 1) hx1lt]
    calc
      (1 - x 0)⁻¹ * (1 - x 1)⁻¹ ≤ 2 * 2 :=
        mul_le_mul hInv0 hInv1 (by positivity) (by positivity)
      _ = 4 := by norm_num
  have hGsumBound : (∑' m : ℕ, G m) ≤ 2 * x 2 ^ J := by
    have hden : (1 - x 2)⁻¹ ≤ 2 := by
      have hhalf : (1 : ℝ) / 2 ≤ 1 - x 2 := by linarith [hz]
      calc
        (1 - x 2)⁻¹ = 1 / (1 - x 2) := by rw [one_div]
        _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hhalf
        _ = 2 := by norm_num
    calc
      (∑' m : ℕ, G m) = x 2 ^ J * (1 - x 2)⁻¹ := by
        simpa [G] using tsum_geometric_tail (hx 2) hx2lt J
      _ ≤ x 2 ^ J * 2 := mul_le_mul_of_nonneg_left hden (pow_nonneg (hx 2) _)
      _ = 2 * x 2 ^ J := by ring
  have hGsumNonneg : 0 ≤ ∑' m : ℕ, G m := tsum_nonneg hGnonneg
  have hfactor : (∑' p : (ℕ × ℕ) × ℕ, P p.1 * G p.2) =
      (∑' p : ℕ × ℕ, P p) * ∑' m : ℕ, G m :=
    (hbase.tsum_mul_tsum hG hProduct).symm
  calc
    _ = (∑' p : ℕ × ℕ, P p) * ∑' m : ℕ, G m := hAlpha.trans hfactor
    _ ≤ 4 * (2 * x 2 ^ J) := by
      exact mul_le_mul hPsumBound hGsumBound hGsumNonneg (by norm_num)
    _ = 8 * x 2 ^ J := by ring

private theorem mem_reducedIndexSet_iff (K J : ℕ) (α : Fin 3 → ℕ) :
    α ∈ reducedIndexSet K J ↔ α 0 + α 1 ≤ K ∧ α 2 < J := by
  classical
  simp only [reducedIndexSet, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h01, h2⟩
    refine ⟨?_, ⟨h01, h2⟩⟩
    have hKbound : K < K + J + 1 := by omega
    have hJbound : J < K + J + 1 := by omega
    intro i
    fin_cases i
    · exact lt_of_le_of_lt (by omega : α 0 ≤ K) hKbound
    · exact lt_of_le_of_lt (by omega : α 1 ≤ K) hKbound
    · exact lt_of_lt_of_le h2 hJbound.le

/- Proof sketch. Scale: `g X = f (fun i => ρ i * X i)` is analytic near `closedBall 0 1` (sup norm) and bounded by `M` there. `Hilbert16.MixedLayers.exists_polydisc_taylor 3` gives `c₀` and the `HasSum` of the jets of `g` at `X` for `‖X‖ < c₀`; jets of `g` at `0` are `(∏ i, ρ i ^ α i) *` jets of `f` at `0` (induction on the word, chain rule for the diagonal scaling), so at `X i = y i / ρ i` the terms are `tripleCoefficient f α * ∏ i, y i ^ α i`. Take `c = min (c₀ / 2) (1 / 2)`. Cauchy (`norm_complexProfileJet_div_factorial_le`, radii `ρ`) gives `‖tripleCoefficient f α‖ ≤ M * ∏ i, (ρ i)⁻¹ ^ α i`, so each term is at most `M * ∏ x i ^ α i` with `x i = ‖y i‖ / ρ i`. A multi-index outside `reducedIndexSet K J` has `α 0 + α 1 ≥ K + 1` or `α 2 ≥ J`; with `s = x 0 + x 1 ≤ 1/2`, `x 2 ≤ 1/2`, geometric sums bound the first family by `4 M s ^ (K + 1)` and the second by `8 M (x 2) ^ J`. Membership: `α ∈ reducedIndexSet K J ↔ α 0 + α 1 ≤ K ∧ α 2 < J`. -/
/-- Truncating the three-variable Taylor series at total degree `K` in the first two variables and degree below `J` in the last leaves a remainder bounded by the `(K + 1)`-st power of the first two normalized variables plus the `J`-th power of the last. -/
theorem exists_tripleTaylor_remainder : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
    ∀ (f : ComplexSpace 3 → ℂ) (U : Set (ComplexSpace 3)) (ρ : Fin 3 → ℝ) (M : ℝ),
      (∀ i, 0 < ρ i) → AnalyticOnNhd ℂ f U →
      (∀ y : ComplexSpace 3, (∀ i, ‖y i‖ ≤ ρ i) → y ∈ U) →
      (∀ y : ComplexSpace 3, (∀ i, ‖y i‖ ≤ ρ i) → ‖f y‖ ≤ M) →
      ∀ (K J : ℕ) (y : ComplexSpace 3), ‖y 0‖ / ρ 0 + ‖y 1‖ / ρ 1 ≤ c → ‖y 2‖ / ρ 2 ≤ c →
        ‖f y - ∑ α ∈ reducedIndexSet K J, tripleCoefficient f α * ∏ i, y i ^ α i‖ ≤
          8 * M * ((‖y 0‖ / ρ 0 + ‖y 1‖ / ρ 1) ^ (K + 1) + (‖y 2‖ / ρ 2) ^ J) := by
  obtain ⟨c₀, hc₀, hTaylor⟩ := Hilbert16.MixedLayers.exists_polydisc_taylor 3
  let c : ℝ := min (c₀ / 2) (1 / 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcHalf : c ≤ 1 / 2 := min_le_right _ _
  have hcTaylor : c < c₀ := by
    dsimp [c]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨c, hc, hcHalf, ?_⟩
  intro f U ρ M hr hf hU hM K J y hy01 hy2
  let T := tripleScale ρ
  let V : Set (ComplexSpace 3) := T ⁻¹' U
  let g : ComplexSpace 3 → ℂ := fun X => f (T X)
  let X : ComplexSpace 3 := fun i => y i / (ρ i : ℂ)
  let u : Fin 3 → ℝ := fun i => ‖y i‖ / ρ i
  have hy0 : ∀ i, ‖(0 : ComplexSpace 3) i‖ ≤ ρ i := by
    intro i
    simpa using (hr i).le
  have hf0 : AnalyticAt ℂ f 0 := hf 0 (hU 0 hy0)
  have hg : AnalyticOnNhd ℂ g V := by
    intro Z hZ
    have hfZ : AnalyticAt ℂ f (T Z) := hf (T Z) hZ
    exact hfZ.comp (T.analyticAt Z)
  have hclosed : Metric.closedBall 0 1 ⊆ V := by
    intro Z hZ
    change T Z ∈ U
    apply hU
    have hZnorm : ‖Z‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hZ
    intro i
    have hZi : ‖Z i‖ ≤ 1 := (norm_le_pi_norm Z i).trans hZnorm
    rw [tripleScale_apply]
    calc
      ‖(ρ i : ℂ) * Z i‖ = ρ i * ‖Z i‖ := by simp [abs_of_pos (hr i)]
      _ ≤ ρ i := by
        calc
          ρ i * ‖Z i‖ ≤ ρ i * 1 := mul_le_mul_of_nonneg_left hZi (le_of_lt (hr i))
          _ = ρ i := by ring
  have hbound : ∀ Z ∈ Metric.closedBall (0 : ComplexSpace 3) 1, ‖g Z‖ ≤ M := by
    intro Z hZ
    apply hM (T Z)
    have hZnorm : ‖Z‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hZ
    intro i
    have hZi : ‖Z i‖ ≤ 1 := (norm_le_pi_norm Z i).trans hZnorm
    rw [tripleScale_apply]
    calc
      ‖(ρ i : ℂ) * Z i‖ = ρ i * ‖Z i‖ := by simp [abs_of_pos (hr i)]
      _ ≤ ρ i := by
        calc
          ρ i * ‖Z i‖ ≤ ρ i * 1 := mul_le_mul_of_nonneg_left hZi (le_of_lt (hr i))
          _ = ρ i := by ring
  have hu_nonneg : ∀ i, 0 ≤ u i := by
    intro i
    dsimp [u]
    exact div_nonneg (norm_nonneg _) (le_of_lt (hr i))
  have huCoord : ∀ i, ‖X i‖ = u i := by
    intro i
    dsimp [X, u]
    rw [norm_div]
    have hρnorm : ‖(ρ i : ℂ)‖ = ρ i := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr i)]
    rw [hρnorm]
  have hu01 : u 0 + u 1 ≤ c := by simpa [u] using hy01
  have hu2 : u 2 ≤ c := by simpa [u] using hy2
  have hXcoord : ∀ i, ‖X i‖ ≤ c := by
    intro i
    fin_cases i
    · rw [huCoord]
      exact (le_add_of_nonneg_right (hu_nonneg 1)).trans hu01
    · rw [huCoord]
      exact (le_add_of_nonneg_left (hu_nonneg 0)).trans hu01
    · rw [huCoord]
      exact hu2
  have hXnorm : ‖X‖ ≤ c := (pi_norm_le_iff_of_nonneg hc.le).2 hXcoord
  have hXsmall : ‖X‖ < c₀ * 1 := by
    calc
      ‖X‖ ≤ c := hXnorm
      _ < c₀ := hcTaylor
      _ = c₀ * 1 := by ring
  have hTaylorX : HasSum
      (fun α : Fin 3 → ℕ =>
        complexProfileJet ((List.finRange 3).flatMap fun i => List.replicate (α i) i) g 0 /
          (∏ i, ((α i).factorial : ℂ)) * ∏ i, X i ^ α i) (g X) :=
    hTaylor g V 1 M (by norm_num) hg hclosed hbound X hXsmall
  have hTX : T X = y := by
    ext i
    rw [tripleScale_apply]
    dsimp [X]
    field_simp [ne_of_gt (hr i)]
  have hcoeff (α : Fin 3 → ℕ) :
      tripleCoefficient g α = tripleCoefficient f α * ∏ i, (ρ i : ℂ) ^ α i := by
    simpa [g, T] using tripleScale_coefficient ρ hf0 α
  have hmon (α : Fin 3 → ℕ) :
      (∏ i, (ρ i : ℂ) ^ α i) * ∏ i, X i ^ α i = ∏ i, y i ^ α i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [← mul_pow]
    rw [show (ρ i : ℂ) * X i = y i by
      rw [← congrFun hTX i]
      exact (tripleScale_apply ρ X i)]
  let term : (Fin 3 → ℕ) → ℂ := fun α =>
    tripleCoefficient f α * ∏ i, y i ^ α i
  have hterm (α : Fin 3 → ℕ) :
      (complexProfileJet ((List.finRange 3).flatMap fun i => List.replicate (α i) i) g 0 /
        (∏ i, ((α i).factorial : ℂ)) * ∏ i, X i ^ α i) = term α := by
    change tripleCoefficient g α * ∏ i, X i ^ α i = term α
    rw [hcoeff]
    dsimp [term]
    calc
      (tripleCoefficient f α * ∏ i, (ρ i : ℂ) ^ α i) * ∏ i, X i ^ α i =
          tripleCoefficient f α *
            ((∏ i, (ρ i : ℂ) ^ α i) * ∏ i, X i ^ α i) := by ring
      _ = tripleCoefficient f α * ∏ i, y i ^ α i := by rw [hmon]
  have hTaylorTarget : HasSum term (f y) := by
    have h := HasSum.congr_fun hTaylorX (fun α => (hterm α).symm)
    simpa [term, g, hTX] using h
  have hM0 : 0 ≤ M := by
    have h := hM 0 hy0
    exact (norm_nonneg (f 0)).trans h
  have htermNorm (α : Fin 3 → ℕ) :
      ‖term α‖ ≤ M * ∏ i, u i ^ α i := by
    have hcoeffBound := tripleCoefficient_scaled_norm_le hr hf hU hM α
    have hscaled : term α =
        (tripleCoefficient f α * ∏ i, (ρ i : ℂ) ^ α i) * ∏ i, X i ^ α i := by
      change tripleCoefficient f α * ∏ i, y i ^ α i = _
      calc
        tripleCoefficient f α * ∏ i, y i ^ α i =
            tripleCoefficient f α *
              ((∏ i, (ρ i : ℂ) ^ α i) * ∏ i, X i ^ α i) := by rw [hmon]
        _ = (tripleCoefficient f α * ∏ i, (ρ i : ℂ) ^ α i) *
              ∏ i, X i ^ α i := by ring
    rw [hscaled, norm_mul]
    have hnormMon : ‖∏ i, X i ^ α i‖ = ∏ i, u i ^ α i := by
      rw [norm_prod]
      simp only [norm_pow, huCoord]
    rw [hnormMon]
    exact mul_le_mul_of_nonneg_right hcoeffBound (Finset.prod_nonneg fun i hi => pow_nonneg (hu_nonneg i) _)
  let S : Finset (Fin 3 → ℕ) := reducedIndexSet K J
  have hdecomp :
      (∑ α ∈ S, term α) + ∑' α : {α // α ∉ S}, term α = f y := by
    calc
      (∑ α ∈ S, term α) + ∑' α : {α // α ∉ S}, term α = ∑' α, term α :=
        hTaylorTarget.summable.sum_add_tsum_subtype_compl S
      _ = f y := hTaylorTarget.tsum_eq
  have hrem : f y - ∑ α ∈ S, term α = ∑' α : {α // α ∉ S}, term α := by
    calc
      f y - ∑ α ∈ S, term α =
          ((∑ α ∈ S, term α) + ∑' α : {α // α ∉ S}, term α) - ∑ α ∈ S, term α := by rw [hdecomp]
      _ = ∑' α : {α // α ∉ S}, term α := by abel
  have hNormSub : Summable (fun α : {α // α ∉ S} => ‖term α‖) :=
    (hTaylorTarget.summable.norm).subtype _
  have hremNorm : ‖f y - ∑ α ∈ S, term α‖ ≤ ∑' α : {α // α ∉ S}, ‖term α‖ := by
    rw [hrem]
    exact norm_tsum_le_tsum_norm hNormSub
  let firstBad : (Fin 3 → ℕ) → ℝ := fun α =>
    if K + 1 ≤ α 0 + α 1 then ∏ i, u i ^ α i else 0
  let lastBad : (Fin 3 → ℕ) → ℝ := fun α =>
    if J ≤ α 2 then ∏ i, u i ^ α i else 0
  let major : (Fin 3 → ℕ) → ℝ := fun α => M * (firstBad α + lastBad α)
  have huLe : ∀ i, u i ≤ c := by
    intro i
    rw [← huCoord i]
    exact hXcoord i
  have huLt : ∀ i, u i < 1 := by
    intro i
    exact lt_of_le_of_lt (huLe i) (lt_of_le_of_lt hcHalf (by norm_num))
  have hGeom : Summable (fun α : Fin 3 → ℕ => ∏ i, u i ^ α i) :=
    tripleGeomSummable u hu_nonneg huLt
  have hFirstNonneg : ∀ α, 0 ≤ firstBad α := by
    intro α
    change 0 ≤ (if K + 1 ≤ α 0 + α 1 then ∏ i, u i ^ α i else 0)
    split_ifs with h
    · exact Finset.prod_nonneg fun i hi => pow_nonneg (hu_nonneg i) _
    · exact le_rfl
  have hLastNonneg : ∀ α, 0 ≤ lastBad α := by
    intro α
    change 0 ≤ (if J ≤ α 2 then ∏ i, u i ^ α i else 0)
    split_ifs with h
    · exact Finset.prod_nonneg fun i hi => pow_nonneg (hu_nonneg i) _
    · exact le_rfl
  have hFirstLe : ∀ α, firstBad α ≤ ∏ i, u i ^ α i := by
    intro α
    change (if K + 1 ≤ α 0 + α 1 then ∏ i, u i ^ α i else 0) ≤ _
    split_ifs with h
    · exact le_rfl
    · exact Finset.prod_nonneg fun i hi => pow_nonneg (hu_nonneg i) _
  have hLastLe : ∀ α, lastBad α ≤ ∏ i, u i ^ α i := by
    intro α
    change (if J ≤ α 2 then ∏ i, u i ^ α i else 0) ≤ _
    split_ifs with h
    · exact le_rfl
    · exact Finset.prod_nonneg fun i hi => pow_nonneg (hu_nonneg i) _
  have hFirstSummable : Summable firstBad := hGeom.of_nonneg_of_le hFirstNonneg hFirstLe
  have hLastSummable : Summable lastBad := hGeom.of_nonneg_of_le hLastNonneg hLastLe
  have hMajorSummable : Summable major := by
    dsimp [major]
    exact (hFirstSummable.add hLastSummable).mul_left M
  have hMajorNonneg : ∀ α, 0 ≤ major α := by
    intro α
    dsimp [major]
    exact mul_nonneg hM0 (add_nonneg (hFirstNonneg α) (hLastNonneg α))
  have hbad (a : {α // α ∉ S}) :
      K + 1 ≤ a.1 0 + a.1 1 ∨ J ≤ a.1 2 := by
    by_cases h01 : K + 1 ≤ a.1 0 + a.1 1
    · exact Or.inl h01
    · by_cases h2 : J ≤ a.1 2
      · exact Or.inr h2
      · have h01le : a.1 0 + a.1 1 ≤ K := by omega
        have h2lt : a.1 2 < J := by omega
        exact False.elim (a.2 ((mem_reducedIndexSet_iff K J a.1).2 ⟨h01le, h2lt⟩))
  have hMajorPoint : ∀ a : {α // α ∉ S}, ‖term a.1‖ ≤ major a.1 := by
    intro a
    have hmon : ∏ i, u i ^ a.1 i ≤ firstBad a.1 + lastBad a.1 := by
      rcases hbad a with hfirst | hlast
      · have hfirst' : firstBad a.1 = ∏ i, u i ^ a.1 i := by
          change (if K + 1 ≤ a.1 0 + a.1 1 then ∏ i, u i ^ a.1 i else 0) = _
          rw [if_pos hfirst]
        rw [hfirst']
        exact le_add_of_nonneg_right (hLastNonneg a.1)
      · have hlast' : lastBad a.1 = ∏ i, u i ^ a.1 i := by
          change (if J ≤ a.1 2 then ∏ i, u i ^ a.1 i else 0) = _
          rw [if_pos hlast]
        rw [hlast']
        exact le_add_of_nonneg_left (hFirstNonneg a.1)
    calc
      ‖term a.1‖ ≤ M * ∏ i, u i ^ a.1 i := htermNorm a.1
      _ ≤ major a.1 := by
        exact mul_le_mul_of_nonneg_left hmon hM0
  have hMajorSub :
      (∑' a : {α // α ∉ S}, major a.1) ≤ ∑' α, major α :=
    Summable.tsum_subtype_le major (fun α => α ∉ S) hMajorNonneg hMajorSummable
  have hmajorTsum : ∑' α, major α =
      M * ((∑' α, firstBad α) + ∑' α, lastBad α) := by
    calc
      ∑' α, major α = M * ∑' α, (firstBad α + lastBad α) := by
        simp [major, tsum_mul_left]
      _ = M * ((∑' α, firstBad α) + ∑' α, lastBad α) := by
        rw [hFirstSummable.tsum_add hLastSummable]
  have hpairRad : u 0 + u 1 ≤ 1 / 2 := le_trans hu01 hcHalf
  have hlastRad : u 2 ≤ 1 / 2 := le_trans hu2 hcHalf
  have hFirstTail := triple_first_geometric_tail u hu_nonneg hpairRad hlastRad (K + 1)
  have hLastTail := triple_last_geometric_tail u hu_nonneg hpairRad hlastRad J
  have hMajorBound : ∑' α, major α ≤
      M * (4 * (u 0 + u 1) ^ (K + 1) + 8 * (u 2) ^ J) := by
    rw [hmajorTsum]
    exact mul_le_mul_of_nonneg_left (add_le_add hFirstTail hLastTail) hM0
  calc
    ‖f y - ∑ α ∈ S, term α‖ ≤ ∑' a : {α // α ∉ S}, ‖term a.1‖ := hremNorm
    _ ≤ ∑' a : {α // α ∉ S}, major a.1 :=
      hNormSub.tsum_le_tsum hMajorPoint (hMajorSummable.subtype _)
    _ ≤ ∑' α, major α := hMajorSub
    _ ≤ M * (4 * (u 0 + u 1) ^ (K + 1) + 8 * (u 2) ^ J) := hMajorBound
    _ ≤ 8 * M * ((u 0 + u 1) ^ (K + 1) + (u 2) ^ J) := by
      have hp : 0 ≤ (u 0 + u 1) ^ (K + 1) := pow_nonneg (add_nonneg (hu_nonneg 0) (hu_nonneg 1)) _
      have hq : 0 ≤ (u 2) ^ J := pow_nonneg (hu_nonneg 2) _
      nlinarith [hM0, hp, hq]

end Hilbert16.OneRateLayers
