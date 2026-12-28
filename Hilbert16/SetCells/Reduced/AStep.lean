import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.AddStep
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.CommonCenter
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.MonomialSide
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.ReducedOn
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# The composition claim one dimension higher

On each cylinder an analytic function of bounded reduced functions is an
analytic function of the leading monomials and the arguments of their
writings, all of them bounded monomials in the distance to the common
center. So the composition claim one dimension higher reduces to analytic
functions of bounded monomials.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- Analytic functions of bounded monomials in the distance to a reduced center
are reduced: on the graph of the center the monomials are functions of the base,
and off it each side is `monomial_comp_side`.
Source: refs/lion-rolin-1997-aif-1583.txt:466–509 (§1.3). -/
theorem monomial_comp (hA : AClaim n) (hB : ReducedAlgebra (R n))
    {S : Set (Space (n + 1))} (hS : RSet (R (n + 1)) S)
    {θ : Space n → ℝ} (hθ : R n θ) {M : ℕ} {c : Fin M → Space n → ℝ} (hc : ∀ j, R n (c j))
    (q : Fin M → ℚ) (hbdd : Bornology.IsBounded (monoArgs θ c q '' S))
    {H : Space M → ℝ} {O : Set (Space M)} (hO : IsOpen O) (hH : AnalyticOnNhd ℝ H O)
    (hcl : closure (monoArgs θ c q '' S) ⊆ O) :
    ReducedOn S (fun z => H (monoArgs θ c q z)) := by
  classical
  have hside (b : Bool) : RSet (R (n + 1)) (sideSet θ b) := by
    cases b
    · simpa [sideSet] using rset_succ_last_lt hB hθ
    · simpa [sideSet] using rset_succ_lt_last hB hθ
  have hG : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) = θ (Fin.init z)} :=
    rset_succ_last_eq hB hθ
  refine ReducedOn.of_cover ![S ∩ {z | z (Fin.last n) = θ (Fin.init z)}, S ∩ sideSet θ true,
    S ∩ sideSet θ false] (fun z hz => ?_) (fun i => ?_)
  · by_cases h : z (Fin.last n) = θ (Fin.init z)
    · exact ⟨0, hz, h⟩
    · obtain ⟨b, hb⟩ := side_mem θ h
      cases b
      · exact ⟨2, hz, hb⟩
      · exact ⟨1, hz, hb⟩
  fin_cases i
  · -- on the graph the monomials are functions of the base point
    let c' : Fin M → Space n → ℝ := fun j x => if q j = 0 then c j x else 0
    have hc' (j : Fin M) : R n (c' j) := by
      by_cases hq : q j = 0
      · simpa [c', hq] using hc j
      · simpa [c', hq] using hB.const 0
    have heq (z : Space (n + 1)) (hz : z ∈ S ∩ {z | z (Fin.last n) = θ (Fin.init z)}) :
        monoArgs θ c q z = fun j => c' j (Fin.init z) := by
      funext j
      have hz2 : z (Fin.last n) = θ (Fin.init z) := hz.2
      have hd : dist₁ θ z = 0 := by simp [dist₁, hz2]
      by_cases hq : q j = 0
      · simp [monoArgs, c', hq, hd]
      · simp [monoArgs, c', hq, hd, Real.zero_rpow (x := ((q j : ℚ) : ℝ)) (by exact_mod_cast hq)]
    -- the base functions are bounded with closure of their range in `O`
    let SG := S ∩ {z : Space (n + 1) | z (Fin.last n) = θ (Fin.init z)}
    have hSG : RSet (R (n + 1)) SG := hS.inter hG
    by_cases hne : SG.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, Fin.elim0, fun l => Fin.elim0 l,
        fun z hz => absurd hz (by show z ∉ SG; rw [hne]; exact notMem_empty z),
        fun l => Fin.elim0 l⟩
    obtain ⟨z₀, hz₀⟩ := hne
    let B₀ : Set (Space n) := {x | ∃ t, (Fin.snoc x t : Space (n + 1)) ∈ SG}
    have hB₀ : RSet (R n) B₀ := rset_proj hB hSG
    let v₀ := monoArgs θ c q z₀
    let c'' : Fin M → Space n → ℝ := fun j x => if x ∈ B₀ then c' j x else v₀ j
    have hc'' (j : Fin M) : R n (c'' j) := hB.ite hB₀ (hc' j) (hB.const _)
    have hrange : range (fun x j => c'' j x) ⊆ monoArgs θ c q '' S := by
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ B₀
      · obtain ⟨t, ht⟩ := hx
        refine ⟨Fin.snoc x t, ht.1, ?_⟩
        rw [heq _ ht]
        funext j
        have hx' : x ∈ B₀ := ⟨t, ht⟩
        simp only [c'', Fin.init_snoc, hx', ite_true]
      · refine ⟨z₀, hz₀.1, ?_⟩
        funext j
        simp [c'', hx, v₀]
    have hh := hA M c'' hc'' (hbdd.subset hrange) H O hO ((closure_mono hrange).trans hcl) hH
    refine ReducedOn.of_writing hSG ((Writing.ofBase hB SG hh).congr (fun z hz => ?_))
    show H (fun j => c'' j (Fin.init z)) = H (monoArgs θ c q z)
    rw [heq z hz]
    congr 1
    funext j
    have hx : Fin.init z ∈ B₀ := ⟨z (Fin.last n), by rw [Fin.snoc_init_self]; exact hz⟩
    simp [c'', hx]
  · exact monomial_comp_side hA hB (hS.inter (hside true)) hθ true inter_subset_right hc q
      (hbdd.subset (image_mono inter_subset_left)) hO hH
      ((closure_mono (image_mono inter_subset_left)).trans hcl)
  · exact monomial_comp_side hA hB (hS.inter (hside false)) hθ false inter_subset_right hc q
      (hbdd.subset (image_mono inter_subset_left)) hO hH
      ((closure_mono (image_mono inter_subset_left)).trans hcl)

/-- The composition claim one dimension higher, from analytic functions of monomials.
Source: refs/lion-rolin-1997-aif-1583.txt:466–509 (§1.3). -/
theorem aClaim_succ_of (hA : AClaim n) (hB : ReducedAlgebra (R n)) : AClaim (n + 1) := by
  classical
  intro m g hg hgbdd F O hO hgcl hF
  obtain ⟨k, D, hD, hcov, hCW⟩ := exists_common_center hB g hg
  refine R_succ_of_reducedOn hB (ReducedOn.of_cover D (fun z _ => hcov z) (fun j => ?_))
  let CW := (hCW j).some
  let W := CW.W
  -- the monomials: leading monomials, then the arguments of each writing
  let ι := Fin m ⊕ (Σ i, Fin (W i).M)
  let e := Fintype.equivFin ι
  let cι : ι → Space n → ℝ := fun a => match a with
    | Sum.inl i => (W i).A
    | Sum.inr ⟨i, l⟩ => (W i).c l
  let qι : ι → ℚ := fun a => match a with
    | Sum.inl i => (W i).r
    | Sum.inr ⟨i, l⟩ => (W i).q l
  let c : Fin (Fintype.card ι) → Space n → ℝ := fun t => cι (e.symm t)
  let q : Fin (Fintype.card ι) → ℚ := fun t => qι (e.symm t)
  have hc : ∀ t, R n (c t) := fun t => by
    show R n (cι (e.symm t))
    rcases e.symm t with i | ⟨i, l⟩
    · exact (W i).hA
    · exact (W i).hc l
  let lead : Space (Fintype.card ι) → Fin m → ℝ := fun v i => v (e (Sum.inl i))
  let argsOf : Space (Fintype.card ι) → (i : Fin m) → Space (W i).M :=
    fun v i l => v (e (Sum.inr ⟨i, l⟩))
  let Φ : Space (Fintype.card ι) → Space m := fun v i => lead v i * (W i).V (argsOf v i)
  let H : Space (Fintype.card ι) → ℝ := fun v => F (Φ v)
  -- on the cylinder, the monomials evaluate the writings
  have hargs (z : Space (n + 1)) (i : Fin m) :
      argsOf (monoArgs CW.θ c q z) i = monoArgs (W i).θ (W i).c (W i).q z := by
    funext l
    simp only [argsOf, monoArgs, c, q, Equiv.symm_apply_apply, cι, qι, CW.hW i, W]
  have hlead (z : Space (n + 1)) (i : Fin m) :
      lead (monoArgs CW.θ c q z) i = (W i).A (Fin.init z) * dist₁ (W i).θ z ^ ((W i).r : ℝ) := by
    simp only [lead, monoArgs, c, q, Equiv.symm_apply_apply, cι, qι, CW.hW i, W]
  have hΦ (z : Space (n + 1)) (hz : z ∈ D j) : Φ (monoArgs CW.θ c q z) = fun i => g i z := by
    funext i
    simp only [Φ, hlead, hargs]
    exact ((W i).heq z hz).symm
  -- bounds
  obtain ⟨Kg, hKg⟩ := coord_bound hgbdd
  have hVb (i : Fin m) := (W i).V_bounds
  choose kV KV hkV hVbd using hVb
  have hAb (i : Fin m) := coord_bound (W i).hbdd
  choose Ka hKa using hAb
  have hcoord (t : Fin (Fintype.card ι)) : ∃ K : ℝ, ∀ z ∈ D j,
      |monoArgs CW.θ c q z t| ≤ K := by
    have ht : t = e (e.symm t) := (e.apply_symm_apply t).symm
    rcases hs : e.symm t with i | ⟨i, l⟩
    · refine ⟨Kg / kV i, fun z hz => ?_⟩
      have h1 : monoArgs CW.θ c q z t = lead (monoArgs CW.θ c q z) i := by
        simp only [lead]; rw [← hs, e.apply_symm_apply]
      rw [h1, hlead]
      have hgz := (W i).heq z hz
      have hV := (hVbd i z hz).1
      have hVpos := lt_of_lt_of_le (hkV i) hV
      have hgb : |g i z| ≤ Kg := hKg _ ⟨z, rfl⟩ i
      rw [le_div_iff₀ (hkV i)]
      calc |(W i).A (Fin.init z) * dist₁ (W i).θ z ^ ((W i).r : ℝ)| * kV i
          ≤ |(W i).A (Fin.init z) * dist₁ (W i).θ z ^ ((W i).r : ℝ)| *
            (W i).V (monoArgs (W i).θ (W i).c (W i).q z) :=
            mul_le_mul_of_nonneg_left hV (abs_nonneg _)
        _ = |g i z| := by rw [hgz, abs_mul (_ * _), abs_of_pos hVpos]
        _ ≤ Kg := hgb
    · refine ⟨Ka i, fun z hz => ?_⟩
      have h1 : monoArgs CW.θ c q z t = argsOf (monoArgs CW.θ c q z) i l := by
        simp only [argsOf]; rw [← hs, e.apply_symm_apply]
      rw [h1, hargs]
      exact hKa i _ (mem_image_of_mem _ hz) l
  choose Kt hKt using hcoord
  have hbdd : Bornology.IsBounded (monoArgs CW.θ c q '' D j) := by
    refine isBounded_of_coord (∑ t, |Kt t|) ?_
    rintro _ ⟨z, hz, rfl⟩ t
    exact le_trans (hKt t z hz) (le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun t => |Kt t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)))
  -- the open set where `H` is analytic
  have hargsC (i : Fin m) : Continuous (fun v : Space (Fintype.card ι) => argsOf v i) :=
    continuous_pi fun l => continuous_apply _
  have hargsA (i : Fin m) (v : Space (Fintype.card ι)) :
      AnalyticAt ℝ (fun v : Space (Fintype.card ι) => argsOf v i) v :=
    (ContinuousLinearMap.pi (fun l => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (Fintype.card ι) => ℝ) (e (Sum.inr ⟨i, l⟩)))).analyticAt v
  let OA : Set (Space (Fintype.card ι)) := ⋂ i, (fun v => argsOf v i) ⁻¹' (W i).O
  have hOA : IsOpen OA := isOpen_iInter_of_finite fun i => (W i).hO.preimage (hargsC i)
  have hΦA : ∀ v ∈ OA, AnalyticAt ℝ Φ v := by
    intro v hv
    refine AnalyticAt.pi fun i => ?_
    have hv' : argsOf v i ∈ (W i).O := mem_iInter.mp hv i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Fintype.card ι) => ℝ)
      (e (Sum.inl i))).analyticAt v).mul (((W i).hV _ hv').comp (hargsA i v))
  have hΦC : ContinuousOn Φ OA := fun v hv => (hΦA v hv).continuousAt.continuousWithinAt
  let OH := OA ∩ Φ ⁻¹' O
  have hOH : IsOpen OH := hΦC.isOpen_inter_preimage hOA hO
  have hHA : AnalyticOnNhd ℝ H OH := fun v hv => (hF _ hv.2).comp (hΦA v hv.1)
  have hclH : closure (monoArgs CW.θ c q '' D j) ⊆ OH := by
    intro v hv
    have hvA : v ∈ OA := by
      refine mem_iInter.mpr fun i => (W i).hclosure ?_
      refine map_mem_closure (hargsC i) hv ?_
      rintro _ ⟨z, hz, rfl⟩
      show argsOf (monoArgs CW.θ c q z) i ∈ _
      rw [hargs]
      exact mem_image_of_mem _ hz
    refine ⟨hvA, hgcl ?_⟩
    have hmem := ((hΦA v hvA).continuousAt.continuousWithinAt
      (s := monoArgs CW.θ c q '' D j)).mem_closure_image hv
    refine closure_mono ?_ hmem
    rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
    rw [hΦ z hz]
    exact ⟨z, rfl⟩
  have hred := monomial_comp hA hB (rset_succ_of_rcyl hB (hD j)) CW.hθ hc q hbdd hOH hHA hclH
  refine hred.congr (rset_succ_of_rcyl hB (hD j)) (fun z hz => ?_)
  show F (Φ (monoArgs CW.θ c q z)) = F (fun i => g i z)
  rw [hΦ z hz]

end Hilbert16.SetCells.Reduced
