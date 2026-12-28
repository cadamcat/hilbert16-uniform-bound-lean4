import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.RegularBlocks
import Hilbert16.CleanRoom.Calculus.RegularRealControl
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.CxAffine
import Hilbert16.FlagPaths.CxBoundary
import Hilbert16.FlagPaths.CxCapped
import Hilbert16.FlagPaths.CxDependent
import Hilbert16.FlagPaths.CxFree
import Hilbert16.FlagPaths.CxGood
import Hilbert16.FlagPaths.CxInduction
import Hilbert16.FlagPaths.CxSetup
import Hilbert16.FlagPaths.CxValues
import Hilbert16.FlagPaths.LeadingDifference
import Hilbert16.FlagPaths.RealAffine
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealDependent
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Tail
import Hilbert16.FlagPaths.VertCalc
/-! # Vertical control of the paths of a regular sequence

Source: `02-flags.tex:389–407,505–553`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagPaths.RegularBlocks

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}

theorem cgood_dependent (hall : ∀ i, Good V S i) (hA : RegularBlocks A) (hJ : 1 ≤ J) (hS2 : 2 ≤ S)
    (hSJ : S ≤ J) {d : Fin m} (hd : d ∉ Set.range F.freeNode) (hcg : ∀ l, d < l → CGood V S l) :
    CGood V S d := by
  have h : d.val + 1 < m := by
    by_contra hlast
    exact hd (last_mem_range (by have := d.isLt; omega))
  set e := succNode d h
  have hde : d < e := succNode_lt d h
  obtain ⟨Kd, Pd, hKd, hjd⟩ := cdep_vjets hall hJ hS2 hSJ hd hcg
  refine ⟨⟨Kd, Pd, hKd, hjd⟩, cgaps_of_adjacent h (hall d) (hcg e hde) ?_ (hall e)⟩
  by_cases hfree : e ∈ Set.range F.freeNode
  · -- block end
    obtain ⟨ck, hlc', hek, hcore⟩ := blockEnd_core hSJ hA hd (fun j hj => hall j) h hfree
    obtain ⟨Ke, Pe, hKe, hje⟩ := (hcg e hde).vjets
    set a := F.coefficient d (F.freeNode ck)
    have ha : 0 < a := hlc'.2.2.1
    set M := coeffMass (F.coefficient d)
    have hM0 : 0 ≤ M := coeffMass_nonneg _
    set lam := min (a / 2) 1
    have hlam0 : 0 < lam := lt_min (by positivity) one_pos
    have hlam1 : lam ≤ 1 := min_le_right _ _
    set Kc := 3 * M + 1
    have hbigZ : Tail (startOf V) (fun q u => Kc + 1 / lam ^ 2 ≤ Real.exp (pathLog V q (F.freeNode ck) u)) := by
      refine ((hall (F.freeNode ck)).exp_le.and (Tail.start_ge (tendsto_startOf V) (Kc + 1 / lam ^ 2))).mono
        fun q u _ ⟨h1, h2⟩ => ?_
      have := Real.add_one_le_exp u
      have := Real.add_one_le_exp (pathLog V q (F.freeNode ck) u)
      linarith
    refine ⟨((Kd + Ke) * Kc * 2 ^ (max Pd Pe) * (2 ^ (max Pd Pe) / lam)), max Pd Pe, by positivity,
      ((((hjd.and hje).and hcore).and hbigZ).and ((hall d).exp_le.and ((hall e).exp_le.and
        (Tail.start_ge (tendsto_startOf V) 0)))).mono
        fun q u hu ⟨⟨⟨⟨jd, je⟩, g1, g2, _, _, g5⟩, hZ⟩, hed, hee, hu0⟩ sign j hj => ?_⟩
    have hsub := (jd sign j hj).sub (isOpen_segOf (V := V) q j u) (je sign j (hj.trans hde.le))
      (vfun_smooth sign d hu) (vfun_smooth sign e hu)
    refine hsub.mono ?_
    have hfd1 : 1 ≤ pathLog V q d u := (Real.one_le_exp hu0.le).trans hed
    have hfe1 : 1 ≤ pathLog V q e u := (Real.one_le_exp hu0.le).trans hee
    have hZ0 := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hfdK : pathLog V q d u ≤ Kc * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have : pathLog V q d u = gapFun V q d e u + pathLog V q e u := by simp only [gapFun]; ring
      have hMZ : 0 ≤ M * Real.exp (pathLog V q (F.freeNode ck) u) := mul_nonneg hM0 hZ0.le
      simp only [Kc]; nlinarith
    have hfeK : pathLog V q e u ≤ Kc * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have hMZ : 0 ≤ M * Real.exp (pathLog V q (F.freeNode ck) u) := mul_nonneg hM0 hZ0.le
      simp only [Kc]; nlinarith
    have hlZ : lam * Real.exp (pathLog V q (F.freeNode ck) u) ≤ gapFun V q d e u :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hZ0.le) g1
    have hG1 : 1 / lam ≤ gapFun V q d e u := by
      have h1 : 1 / lam ^ 2 ≤ Real.exp (pathLog V q (F.freeNode ck) u) := by
        have : (0:ℝ) ≤ Kc := by positivity
        linarith
      have h2 : lam * (1 / lam ^ 2) ≤ lam * Real.exp (pathLog V q (F.freeNode ck) u) :=
        mul_le_mul_of_nonneg_left h1 hlam0.le
      have h3 : lam * (1 / lam ^ 2) = 1 / lam := by field_simp
      linarith
    exact two_term_scale hKd hKe hfd1 hfe1 hfdK hfeK (by linarith) (by
      have : (0:ℝ) ≤ 1 / lam ^ 2 := by positivity
      linarith) hlam0 hlam1 hlZ hG1
  · -- a dependent successor
    obtain ⟨j₀, hbefore, hpos⟩ := exists_leading_difference A hd hfree hde
    set c : Fin m → ℝ := fun j => F.coefficient d j - F.coefficient e j with hc
    have hj₀ : e ≤ j₀ := by
      by_contra hlt
      push Not at hlt
      have h1 : F.coefficient d j₀ = 0 := by
        by_cases hle : j₀ ≤ d
        · exact F.triangular d j₀ hle
        · push Not at hle
          exfalso
          simp only [e, succNode, Fin.lt_def] at hlt hle; omega
      have h2 : F.coefficient e j₀ = 0 := F.triangular e j₀ hlt.le
      rw [h1, h2] at hpos; norm_num at hpos
    have hdj : d < j₀ := lt_of_lt_of_le hde hj₀
    obtain ⟨K₂, Q, hK₂, haff⟩ := affine_vertical hall hJ hS2 (c := c) (j₀ := j₀) hbefore hdj hcg
    -- the real two-sided bound of the gap
    set β : ℕ → ℝ → ℝ := fun q t => bgFun V q d t - bgFun V q e t with hβ
    have hβs : ∀ q, Smooth (β q) := fun q => (bgFun_smooth q d).sub (bgFun_smooth q e)
    have hβj : Tail (startOf V) (fun q u => ∀ r, r ≤ S + 1 →
        |iteratedDeriv r (β q) u| ≤ 2 * V.constant) := by
      refine ((bgFun_jets hSJ d).and (bgFun_jets hSJ e)).mono fun q u _ ⟨h1, h2⟩ r hr => ?_
      simp only [hβ]
      rw [show (fun t => bgFun V q d t - bgFun V q e t) = bgFun V q d - bgFun V q e from rfl,
        iteratedDeriv_sub ((bgFun_smooth q d).contDiffAt r u) ((bgFun_smooth q e).contDiffAt r u)]
      have := abs_sub (iteratedDeriv r (bgFun V q d) u) (iteratedDeriv r (bgFun V q e) u)
      linarith [h1 r hr, h2 r hr]
    have hG : ∀ q u, startOf V q < u → gapFun V q d e u = affSum c (logs V q) (β q) u := by
      intro q u hu
      unfold gapFun
      rw [pathLog_eq_affSum hd q u hu, pathLog_eq_affSum hfree q u hu]
      simp only [affSum, hc, hβ, sub_mul, Finset.sum_sub_distrib]
      ring
    obtain ⟨hb, _, _, _⟩ := affine_estimates hbefore hpos (fun j hj => hall j)
      hβs (by have := V.constant_positive; positivity) hβj hG
    set lam := min (3 / 4 * c j₀) 1
    have hlam0 : 0 < lam := lt_min (by positivity) one_pos
    have hlam1 : lam ≤ 1 := min_le_right _ _
    set Cβ := ((J : ℝ) + 2) * V.constant + ((J : ℝ) + 2) * V.constant
    have hCβ : 0 ≤ Cβ := by have := V.constant_positive; positivity
    have hGl : Tail (startOf V) (fun q u => 1 / lam ≤ gapFun V q d e u) := by
      have := (hall d).gap_large e hde (1 / lam)
      exact this
    refine ⟨(coeffMass c * K₂ + Cβ) * (2 ^ Q / lam), Q, by
        have := coeffMass_nonneg c; positivity,
      ((((haff.and (bgv_VJ hall hSJ d)).and (bgv_VJ hall hSJ e)).and hb).and
        (hGl.and ((hall j₀).exp_le.and (Tail.start_ge (tendsto_startOf V) 0)))).mono
        fun q u hu ⟨⟨⟨⟨ha', hbd⟩, hbe⟩, l1, _⟩, hl, he0, hu0⟩ sign j hj => ?_⟩
    have hβv := (hbd sign j hj).sub (isOpen_segOf (V := V) q j u) (hbe sign j (hj.trans hde.le))
      (bgv_smooth sign d hu) (bgv_smooth sign e hu)
    have hv := ha' sign j hj (fun w => bgv V q sign j d u w - bgv V q sign j e u w) Cβ hCβ
      ((bgv_smooth sign d hu).sub (bgv_smooth sign e hu)) hβv
    have heq : EqOn (vgap V q sign j d e u) (fun w => ∑ l, (c l : ℂ) *
        Complex.exp (vfun V q sign j l u w) + (bgv V q sign j d u w - bgv V q sign j e u w))
        (segOf V q j u) := by
      intro w hw
      simp only [vgap]
      rw [vfun_dependent_eq hu hd hw, vfun_dependent_eq hu hfree hw]
      simp only [hc]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    refine (hv.congr (isOpen_segOf (V := V) q j u) heq).mono ?_
    have hZ1 : 1 ≤ Real.exp (pathLog V q j₀ u) :=
      Real.one_le_exp (le_trans (Real.exp_pos u).le he0)
    have hsc := plog_scale (P := Q) hlam0 hlam1
      (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le) l1) hZ1 hl
    have hC0 : 0 ≤ coeffMass c * K₂ + Cβ := by have := coeffMass_nonneg c; positivity
    calc (coeffMass c * K₂ + Cβ) * Real.exp (pathLog V q j₀ u) * plog Q (Real.exp (pathLog V q j₀ u))
        = (coeffMass c * K₂ + Cβ) *
            (Real.exp (pathLog V q j₀ u) * plog Q (Real.exp (pathLog V q j₀ u))) := by ring
      _ ≤ (coeffMass c * K₂ + Cβ) *
            (2 ^ Q / lam * (gapFun V q d e u * plog Q (gapFun V q d e u))) :=
          mul_le_mul_of_nonneg_left hsc hC0
      _ = _ := by ring

theorem cgood_step (hall : ∀ i, Good V S i) (hA : RegularBlocks A) (hJ : 1 ≤ J) (hS2 : 2 ≤ S)
    (hSJ : S ≤ J) (i : Fin m) (hcg : ∀ j, i < j → CGood V S j) : CGood V S i := by
  by_cases hfree : i ∈ Set.range F.freeNode
  · obtain ⟨l, rfl⟩ := hfree
    by_cases hlast : (F.freeNode l).val + 1 = m
    · exact cgood_last hall hlast
    · have h : (F.freeNode l).val + 1 < m := by have := (F.freeNode l).isLt; omega
      by_cases hn : succNode (F.freeNode l) h ∈ Set.range F.freeNode
      · obtain ⟨next, hnext⟩ := hn
        have hnextv : (F.freeNode next).val = (F.freeNode l).val + 1 := by rw [hnext]; rfl
        have hlt : F.freeNode l < F.freeNode next := by
          rw [hnext]; exact succNode_lt _ h
        by_cases hcap : ∃ d c, CapOwner A (F.freeNode l) d c
        · obtain ⟨d, c, hc⟩ := hcap
          have hnc : F.freeNode next ≤ F.freeNode c := by
            rw [hnext]; exact succNode_le_of_lt h hc.2.2.1
          exact cgood_capped hall hJ hS2 hnextv hc (hcg _ hlt)
            (hcg _ (lt_of_lt_of_le hlt hnc))
        · exact cgood_uncapped hall hnextv hcap (hcg _ hlt)
      · exact cgood_boundary hall hS2 h hn hcg
  · exact cgood_dependent hall hA hJ hS2 hSJ hfree hcg

theorem cgood_all (hA : RegularBlocks A) (hJ : 1 ≤ J) (hS2 : 2 ≤ S) (hSJ : S ≤ J) :
    ∀ i : Fin m, CGood V S i := by
  have hall := good_all (V := V) hA (by omega) hSJ
  exact node_induction fun i ih => cgood_step hall hA hJ hS2 hSJ i ih

#print axioms cgood_all

end Hilbert16.FlagPaths.RegularBlocks
