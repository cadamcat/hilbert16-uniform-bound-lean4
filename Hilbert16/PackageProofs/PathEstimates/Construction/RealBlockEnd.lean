import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimates.Construction.AffineSum
import Hilbert16.PackageProofs.PathEstimates.Construction.BlockEndBounds
import Hilbert16.PackageProofs.PathEstimates.Construction.Blocks
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCapped
import Hilbert16.PackageProofs.PathEstimates.Construction.RealDependent
import Hilbert16.PackageProofs.PathEstimates.Construction.RealFree
import Hilbert16.PackageProofs.PathEstimates.Construction.RealGood
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.Tail
noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}

theorem dependent_free_gap (hSJ : S ≤ J) (hA : Saturated A) {d : Fin m}
    (hd : d ∉ Set.range F.freeNode) (hg : ∀ j, d < j → Good V S j) (h : d.val + 1 < m)
    (hfree : succNode d h ∈ Set.range F.freeNode) : Good V S d := by
  have hd₁ : (succNode d h).val = d.val + 1 := rfl
  have hlc : LeadingChild F d (leadingOf d hd) := leadingChild_leadingOf hd
  obtain ⟨ck, hck⟩ := free_of_between_leading hA hd hd₁ hfree hlc hlc.2.1 le_rfl
  have hlc' : LeadingChild F d (F.freeNode ck) := by rw [hck]; exact hlc
  have hde : d < succNode d h := succNode_lt d h
  have hek : succNode d h ≤ F.freeNode ck := by rw [hck]; exact succNode_le_of_lt h hlc.2.1
  have hgk : Good V S (F.freeNode ck) := hg _ (lt_of_lt_of_le hde hek)
  have hge : Good V S (succNode d h) := hg _ hde
  have hapos : 0 < F.coefficient d (F.freeNode ck) := hlc'.2.2.1
  have haM : F.coefficient d (F.freeNode ck) ≤ coeffMass (F.coefficient d) := by
    have := abs_le_coeffMass (F.coefficient d) (F.freeNode ck); rwa [abs_of_pos hapos] at this
  obtain ⟨hlead, hjd, _, _⟩ := dependent_node hSJ hd hg
  have hchain := cap_chain hA hd h hfree hlc' hgk ((F.freeNode ck).val - (succNode d h).val)
    (succNode d h) hde (by simp only [Fin.le_def] at hek; omega)
  have htm : (F.freeNode ck).val - (succNode d h).val ≤ m := by omega
  have hmass : Tail (startOf V) (fun q _ => (m : ℝ) * tuningMass X q ≤
      F.coefficient d (F.freeNode ck) / 8) := by
    have : Tendsto (fun q => (m : ℝ) * tuningMass X q) atTop (𝓝 0) := by
      simpa using (tendsto_tuningMass (X := X)).const_mul (m : ℝ)
    exact Tail.of_eventually_index (this.eventually (ge_mem_nhds (by positivity)))
  have hbig : ∀ R, Tail (startOf V) (fun q u => R ≤ pathLog V q (F.freeNode ck) u) := by
    intro R
    refine (hgk.exp_le.and (Tail.start_ge (tendsto_startOf V) R)).mono fun q u _ ⟨h1, h2⟩ => ?_
    have := Real.add_one_le_exp u; linarith
  have hcore : Tail (startOf V) (fun q u =>
      F.coefficient d (F.freeNode ck) / 2 * Real.exp (pathLog V q (F.freeNode ck) u) ≤
        gapFun V q d (succNode d h) u ∧
      gapFun V q d (succNode d h) u ≤
        2 * coeffMass (F.coefficient d) * Real.exp (pathLog V q (F.freeNode ck) u) ∧
      F.coefficient d (F.freeNode ck) / 2 * (Real.exp (pathLog V q (F.freeNode ck) u) *
          deriv (pathLog V q (F.freeNode ck)) u) ≤ deriv (gapFun V q d (succNode d h)) u ∧
      deriv (gapFun V q d (succNode d h)) u ≤ 2 * coeffMass (F.coefficient d) *
        (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (F.freeNode ck)) u) ∧
      pathLog V q (succNode d h) u ≤
        (1 + coeffMass (F.coefficient d)) * Real.exp (pathLog V q (F.freeNode ck) u)) := by
    refine (((((hlead.and hchain).and hmass).and (hbig (16 / F.coefficient d (F.freeNode ck)))).and
      ((rate_pos hge).and (rate_pos hgk))).and (value_le_of_le hek hge)).mono
      fun q u _ ⟨⟨⟨⟨⟨⟨l1, l2, l3, l4⟩, c1, c2⟩, hm⟩, hb⟩, he0, hk0⟩, hv⟩ => ?_
    rw [← hck] at l1 l2 l3 l4
    have htau : ((F.freeNode ck).val - (succNode d h).val : ℕ) * tuningMass X q ≤
        F.coefficient d (F.freeNode ck) / 8 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast htm) (tuningMass_nonneg q)) hm
    have hpt := blockEnd_pointwise hapos haM l1 l2 l3 l4
      c1 c2
      (by have := tuningMass_nonneg (X := X) q; positivity) htau hb hk0.le he0 hv
    rw [show gapFun V q d (succNode d h) u = pathLog V q d u - pathLog V q (succNode d h) u from rfl,
      deriv_gapFun]
    exact hpt
  set a := F.coefficient d (F.freeNode ck)
  set M := coeffMass (F.coefficient d)
  have hM0 : 0 ≤ M := coeffMass_nonneg _
  obtain ⟨Cd, Pd, hCd, hjd'⟩ := hjd
  obtain ⟨C₁, P₁, hC₁, hj₁⟩ := hge.jets
  set lam := min (a / 2) 1
  have hlam0 : 0 < lam := lt_min (by positivity) one_pos
  have hlam1 : lam ≤ 1 := min_le_right _ _
  set K := 3 * M + 1
  set Rbig := max (Real.log (K + 1 / (lam * lam) + 1)) (4 * M / a + 1)
  have hZbig : Tail (startOf V) (fun q u =>
      K + 1 / (lam * lam) ≤ Real.exp (pathLog V q (F.freeNode ck) u) ∧
      4 * M / a + 1 ≤ pathLog V q (F.freeNode ck) u) := by
    refine (hbig Rbig).mono fun q u _ hR => ⟨?_, (le_max_right _ _).trans hR⟩
    calc K + 1 / (lam * lam) ≤ K + 1 / (lam * lam) + 1 := by linarith
      _ = Real.exp (Real.log (K + 1 / (lam * lam) + 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 ((le_max_left _ _).trans hR)
  have hjets : UJets V S (fun q => gapFun V q d (succNode d h)) := by
    refine ⟨((Cd + C₁) * K * 2 ^ (max Pd P₁)) / lam * 2 ^ (max Pd P₁), max Pd P₁,
      by positivity, ?_⟩
    refine ((((hcore.and hZbig).and (hjd'.and hj₁)).and ((pathLog_nonneg hgk).and
      ((hgk.exp_le.and hge.exp_le).and (Tail.start_ge (tendsto_startOf V) 0))))).mono
      fun q u _ ⟨⟨⟨⟨g1, g2, _, _, g5⟩, hZ1, _⟩, jd, j1⟩, hk0, ⟨hek', hee⟩, hu0⟩ => ?_
    have hd1 : 1 ≤ pathLog V q d u := by
      have h0 : 0 ≤ pathLog V q (succNode d h) u := le_trans (Real.exp_pos u).le hee
      have : 1 ≤ Real.exp u := Real.one_le_exp hu0.le
      simp only [gapFun] at g1
      nlinarith [Real.exp_pos (pathLog V q (F.freeNode ck) u), show 0 < a by positivity,
        show a / 2 * 1 ≤ a / 2 * Real.exp (pathLog V q (F.freeNode ck) u) from
          mul_le_mul_of_nonneg_left (Real.one_le_exp hk0) (by positivity)]
    have he1 : 1 ≤ pathLog V q (succNode d h) u := (Real.one_le_exp hu0.le).trans hee
    have hZ := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hKZ : K ≤ Real.exp (pathLog V q (F.freeNode ck) u) := by
      have : 0 ≤ 1 / (lam * lam) := by positivity
      linarith
    have hMZ : 0 ≤ M * Real.exp (pathLog V q (F.freeNode ck) u) := mul_nonneg hM0 hZ.le
    have hfdK : pathLog V q d u ≤ K * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have e1 : pathLog V q d u = gapFun V q d (succNode d h) u + pathLog V q (succNode d h) u := by
        simp only [gapFun]; ring
      have e2 : K * Real.exp (pathLog V q (F.freeNode ck) u) =
          2 * M * Real.exp (pathLog V q (F.freeNode ck) u) +
            (1 + M) * Real.exp (pathLog V q (F.freeNode ck) u) := by simp only [K]; ring
      linarith
    have hfeK : pathLog V q (succNode d h) u ≤ K * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have e2 : K * Real.exp (pathLog V q (F.freeNode ck) u) =
          (1 + M) * Real.exp (pathLog V q (F.freeNode ck) u) +
            2 * M * Real.exp (pathLog V q (F.freeNode ck) u) := by simp only [K]; ring
      linarith
    have hraw := jets_sub_le jd j1 hd1 he1 hfdK hfeK (by linarith) hKZ (pathLog_smooth V q d)
      (pathLog_smooth V q _)
    have hGlam : 1 / lam ≤ gapFun V q d (succNode d h) u := by
      have h1 : lam * Real.exp (pathLog V q (F.freeNode ck) u) ≤ gapFun V q d (succNode d h) u :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hZ.le) g1
      have h2 : 1 / (lam * lam) ≤ Real.exp (pathLog V q (F.freeNode ck) u) := by linarith
      have h3 : lam * (1 / (lam * lam)) = 1 / lam := by field_simp
      nlinarith
    exact jetsAt_of_le_mul hlam0 hlam1
      (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hZ.le) g1)
      (Real.one_le_exp hk0) hGlam (by positivity) hraw
  have hlarge : ULarge V (fun q => gapFun V q d (succNode d h)) := by
    intro R
    refine ((hcore.and (hbig (max R 0 * (2 / a) + 1))).and (pathLog_nonneg hgk)).mono
      fun q u _ ⟨⟨⟨g1, _⟩, hR⟩, hk0⟩ => ?_
    simp only
    have hf := Real.add_one_le_exp (pathLog V q (F.freeNode ck) u)
    have : max R 0 ≤ a / 2 * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have h2 : max R 0 * (2 / a) ≤ Real.exp (pathLog V q (F.freeNode ck) u) := by linarith
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a / 2 by positivity)
      rwa [show a / 2 * (max R 0 * (2 / a)) = max R 0 by field_simp] at this
    linarith [le_max_left R 0]
  have hgrowth : UGrowth V (fun q => gapFun V q d (succNode d h)) := by
    refine ((hcore.and hZbig).and (hgk.growth)).mono
      fun q u _ ⟨⟨⟨_, g2, g3, _⟩, _, hf⟩, hgr⟩ => ?_
    simp only at hgr ⊢
    have hZ := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hΛ : 2 * M / a ≤ deriv (pathLog V q (F.freeNode ck)) u := by
      have : 4 * M / a = 2 * (2 * M / a) := by ring
      linarith
    have : M ≤ a / 2 * deriv (pathLog V q (F.freeNode ck)) u := by
      have := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ a / 2 by positivity)
      rwa [show a / 2 * (2 * M / a) = M by field_simp] at this
    have : M * Real.exp (pathLog V q (F.freeNode ck) u) ≤
        a / 2 * (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (F.freeNode ck)) u) := by
      nlinarith
    linarith
  refine good_dependent_assemble hSJ hd hg h hjets hlarge hgrowth ?_ ?_
  · refine ⟨4 * M / a, ((hcore.and (rate_le_of_le hek hge)).and ((rate_pos hgk).and
      (rate_pos hge))).mono fun q u _ ⟨⟨⟨g1, _, _, g4, _⟩, hr⟩, hk0, he0⟩ => ?_⟩
    have hZ := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hGpos : 0 < gapFun V q d (succNode d h) u := lt_of_lt_of_le (by positivity) g1
    rw [div_le_iff₀ hGpos]
    have e1 : 2 * M * (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (F.freeNode ck)) u) ≤
        2 * M * (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (succNode d h)) u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hZ.le) (by positivity)
    have e2 : 2 * M * (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (succNode d h)) u) =
        4 * M / a * deriv (pathLog V q (succNode d h)) u *
          (a / 2 * Real.exp (pathLog V q (F.freeNode ck) u)) := by
      field_simp; ring
    have e3 : 4 * M / a * deriv (pathLog V q (succNode d h)) u *
          (a / 2 * Real.exp (pathLog V q (F.freeNode ck) u)) ≤
        4 * M / a * deriv (pathLog V q (succNode d h)) u * gapFun V q d (succNode d h) u :=
      mul_le_mul_of_nonneg_left g1 (by positivity)
    linarith
  · refine ⟨Real.log (1 + 2 * M) + 1, ((hcore.and (value_le_of_le hek hge)).and
      ((pathLog_nonneg hgk).and (pathLog_nonneg hge))).mono
      fun q u _ ⟨⟨⟨g1, g2, _⟩, hv⟩, hk0, he0⟩ => ?_⟩
    rw [entering_dependent hd q]
    have hZ1 : 1 ≤ Real.exp (pathLog V q (F.freeNode ck) u) := Real.one_le_exp hk0
    have hZ := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hGpos : 0 < gapFun V q d (succNode d h) u := lt_of_lt_of_le (by positivity) g1
    have hle : 1 + gapFun V q d (succNode d h) u ≤
        (1 + 2 * M) * Real.exp (pathLog V q (F.freeNode ck) u) := by nlinarith
    have hlog := Real.log_le_log (by linarith) hle
    rw [Real.log_mul (by positivity) hZ.ne', Real.log_exp] at hlog
    have h0 : 0 ≤ Real.log (1 + 2 * M) := Real.log_nonneg (by linarith)
    have := mul_nonneg h0 he0
    linarith

end Hilbert16.PackageProofs.PathEstimates
