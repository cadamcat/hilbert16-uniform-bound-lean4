import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimates.Construction.AffineSum
import Hilbert16.PackageProofs.PathEstimates.Construction.Blocks
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCap
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCapJets
import Hilbert16.PackageProofs.PathEstimates.Construction.RealClasses
import Hilbert16.PackageProofs.PathEstimates.Construction.RealFree
import Hilbert16.PackageProofs.PathEstimates.Construction.RealGood
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.Rules
import Hilbert16.PackageProofs.PathEstimates.Construction.Tail
/-!
# Real control at capped free nodes

Source: 02-flags.tex:303–322,426–447.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}

/-- Real logarithms of free nodes agree on the explicit and varied paths. -/
theorem X_referenceLog_free (q : ℕ) (c : Fin k) {t : ℝ} (ht : startOf V q ≤ t) :
    (X.path q).referenceLog (F.freeNode c) t = pathLog V q (F.freeNode c) t := by
  have h1 := (X.path q).free_agreement c t ((X_start_lt V q).trans_le ht)
  have h2 := (V.path q).free_agreement c t ((V_start_lt V q).trans_le ht)
  rw [h1, freeLog_X, ← h2]; rfl

/-- A node with logarithmic growth is nondecreasing from the start. -/
theorem pathLog_ge_start {j : Fin m} (hj : Good V S j) :
    Tail (startOf V) (fun q u => pathLog V q j (startOf V q) ≤ pathLog V q j u) := by
  obtain ⟨q₀, hq₀⟩ := hj.growth.and hj.exp_le
  refine ⟨q₀, fun q hq u hu => ?_⟩
  have hmono : MonotoneOn (pathLog V q j) (Ici (startOf V q)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact ((pathLog_smooth V q j) 0).continuous.continuousOn
    · exact (((pathLog_smooth V q j) 1).differentiable (by norm_num)).differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      obtain ⟨hg, he⟩ := hq₀ q hq x hx
      simp only at hg
      have := Real.exp_pos x
      linarith
  exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hu.le) hu.le

theorem rpow_exp_neg_quarter (x : ℝ) :
    Real.rpow (Real.exp x) (-(1 / 4 : ℝ)) = Real.exp (-x / 4) := by
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]; ring_nf

/-- Rates are ordered: a later node has a smaller rate. -/
theorem rate_le_of_le {i j : Fin m} (hij : i ≤ j) (hi : Good V S i) :
    Tail (startOf V) (fun q u => deriv (pathLog V q j) u ≤ deriv (pathLog V q i) u) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact Tail.of_forall fun _ _ _ => le_rfl
  · refine ((hi.gap_growth j hlt).and (hi.gap_large j hlt 0)).mono fun q u _ ⟨hg, h0⟩ => ?_
    simp only at hg h0
    rw [deriv_gapFun] at hg
    linarith

/-- Values are ordered: a later node has a smaller logarithm. -/
theorem value_le_of_le {i j : Fin m} (hij : i ≤ j) (hi : Good V S i) :
    Tail (startOf V) (fun q u => pathLog V q j u ≤ pathLog V q i u) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact Tail.of_forall fun _ _ _ => le_rfl
  · refine (hi.gap_large j hlt 0).mono fun q u _ h0 => ?_
    simp only [gapFun] at h0; linarith

theorem good_capped {l next : Fin k} (hnext : (F.freeNode next).val = (F.freeNode l).val + 1)
    {d : Fin m} {c : Fin k} (hcap : CapOwner A (F.freeNode l) d c)
    (hn : Good V S (F.freeNode next)) (hc : Good V S (F.freeNode c)) : Good V S (F.freeNode l) := by
  have h : (F.freeNode l).val + 1 < m := by have := (F.freeNode next).isLt; omega
  have hsn : succNode (F.freeNode l) h = F.freeNode next := Fin.ext (by simp [succNode, hnext])
  set n := F.freeNode next with hn_def
  set ch := F.freeNode c with hch_def
  have hlt : F.freeNode l < n := by rw [← hsn]; exact succNode_lt _ h
  have hnch : n ≤ ch := by
    have := hcap.2.2.1
    rw [← hsn]; exact succNode_le_of_lt h this
  have hrule : ∀ q, CappedRule A (X.subsequence q) (X.path q) B (X.tuning q) l next c :=
    fun q => rule_capped (X.rules q l) hnext hcap
  set gap : ℕ → ℝ := fun q => gapAt A (X.subsequence q) (F.freeNode l) n with hgap
  set τ : ℕ → ℝ := fun q => X.tuning q l with hτ_def
  set x0 : ℕ → ℝ := fun q => capInput (gap q) (τ q * A.scale (X.subsequence q) ch) with hx0
  have hτpos : ∀ q, 0 < τ q := fun q => (hrule q).tuning_pos
  have hx0pos : ∀ q, 0 < x0 q := fun q => (hrule q).input_pos
  have hgap_tend : Tendsto gap atTop atTop := tendsto_gapAt X hlt
  have hx0ge : ∀ q, gap q ≤ x0 q := fun q => capInput_ge (hrule q).gap_pos (hrule q).gap_lt
  have hx0_tend : Tendsto x0 atTop atTop := tendsto_atTop_mono hx0ge hgap_tend
  set g : ℕ → ℝ → ℝ := fun q => capFun (x0 q) (anchorOf V q) (τ q) (pathLog V q ch) with hg_def
  have hf : ∀ q u, startOf V q < u →
      pathLog V q (F.freeNode l) u = pathLog V q n u + g q u :=
    fun q u hu => pathLog_capped V hnext hcap hu
  have hgf : ∀ q u, startOf V q < u → gapFun V q (F.freeNode l) n u = g q u := by
    intro q u hu; unfold gapFun; rw [hf q u hu]; ring
  have hgs : ∀ q, Smooth (g q) := fun q => capFun_smooth (hx0pos q) (hτpos q) (pathLog_smooth V q ch)
  -- the tuning floor
  have hfloor : Tail (startOf V) (fun q u =>
      Real.exp (-(pathLog V q ch u) / 4) ≤ τ q) := by
    refine (pathLog_ge_start hc).mono fun q u hu hmono => ?_
    have h1 := (hrule q).tuning_floor
    have h2 : (X.path q).scale ch ((X.path q).anchor - B) =
        Real.exp (pathLog V q ch (startOf V q)) := by
      unfold FreePath.scale
      rw [show (X.path q).anchor - B = startOf V q by rw [startOf, V.same_anchor q],
        X_referenceLog_free q c le_rfl]
    rw [h2, rpow_exp_neg_quarter] at h1
    refine le_trans ?_ h1
    apply Real.exp_le_exp.2
    linarith
  have hstart0 := Tail.start_ge (tendsto_startOf V) 1
  have hxlarge : ∀ M, Tail (startOf V) (fun q u => M ≤ expGap (x0 q) (anchorOf V q) u) :=
    expGap_large hx0_tend
  -- lower bounds for the cap value and the cap
  have hy : Tail (startOf V) (fun q u =>
      Real.exp (3 / 4 * pathLog V q ch u) ≤ τ q * Real.exp (pathLog V q ch u)) := by
    refine hfloor.mono fun q u _ hfl => ?_
    have : Real.exp (3 / 4 * pathLog V q ch u) =
        Real.exp (-(pathLog V q ch u) / 4) * Real.exp (pathLog V q ch u) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right hfl (Real.exp_pos _).le
  have hglarge : ∀ M, Tail (startOf V) (fun q u => M ≤ g q u) := by
    intro M
    refine (((hxlarge (2 * M)).and hy).and (hc.exp_le.and
      (Tail.start_ge (tendsto_startOf V) (Real.log (max (2 * M) 1) * 2)))).mono
      fun q u _ ⟨⟨hx, hyq⟩, he, hu⟩ => ?_
    have hlow := capFun_lower (a := anchorOf V q) (f := pathLog V q ch) (hx0pos q) (hτpos q) u
    have hyM : 2 * M ≤ τ q * Real.exp (pathLog V q ch u) := by
      refine le_trans ?_ hyq
      have h1 : Real.log (max (2 * M) 1) ≤ 3 / 4 * pathLog V q ch u := by
        have : u ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
        have h0 : 0 ≤ Real.log (max (2 * M) 1) := Real.log_nonneg (le_max_right _ _)
        linarith
      calc 2 * M ≤ max (2 * M) 1 := le_max_left _ _
        _ = Real.exp (Real.log (max (2 * M) 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 h1
    have : 2 * M ≤ min (expGap (x0 q) (anchorOf V q) u) (τ q * Real.exp (pathLog V q ch u)) :=
      le_min hx hyM
    simp only [hg_def]
    linarith
  -- rates of the child
  have hrate_c : Tail (startOf V) (fun q u => 1 ≤ deriv (pathLog V q ch) u) := by
    refine (hc.growth.and (hc.exp_le.and hstart0)).mono fun q u _ ⟨hgr, he, hu⟩ => ?_
    simp only at hgr
    have : 2 ≤ Real.exp u := by
      have := Real.add_one_le_exp u; linarith
    linarith
  have hgder : Tail (startOf V) (fun q u =>
      g q u ≤ deriv (g q) u ∧ deriv (g q) u ≤ g q u * deriv (pathLog V q ch) u) :=
    hrate_c.mono fun q u _ h1 =>
      capFun_deriv_bounds (hx0pos q) (hτpos q) (pathLog_smooth V q ch) h1
  have hgpos : ∀ q u, 0 < g q u := fun q u => capFun_pos (hx0pos q) (hτpos q) u
  obtain ⟨Cc, Pc, hCc, hjc⟩ := hc.jets
  obtain ⟨Cn, Pn, hCn, hjn⟩ := hn.jets
  -- jets of the cap
  have hgjets : Tail (startOf V) (fun q u => JetsAt S (capJetConst S Cc Pc)
      ((Pc + 1) * S * S) (g q) u) := by
    refine ((hjc.and hfloor).and ((hxlarge 2).and (hc.exp_le.and hstart0))).mono
      fun q u _ ⟨⟨hj, hfl⟩, hx2, he, hu⟩ => ?_
    have hf1 : 1 ≤ pathLog V q ch u := (Real.one_le_exp (by linarith)).trans he
    exact JetsAt.cap (hx0pos q) (hτpos q) (pathLog_smooth V q ch) hj hCc hf1 hx2 hfl
  set Cg := capJetConst S Cc Pc
  have hCg : 0 ≤ Cg := capJetConst_nonneg S hCc Pc
  have hgapJets : UJets V S (fun q => gapFun V q (F.freeNode l) n) :=
    ⟨Cg, (Pc + 1) * S * S, hCg, hgjets.mono fun q u hu hj => JetsAt.congr (hgf q) hu hj⟩
  have hgapLarge : ULarge V (fun q => gapFun V q (F.freeNode l) n) := fun M =>
    (hglarge M).mono fun q u hu hM => by simp only; rw [hgf q u hu]; exact hM
  have hgapGrowth : UGrowth V (fun q => gapFun V q (F.freeNode l) n) := by
    refine hgder.mono fun q u hu ⟨h1, _⟩ => ?_
    simp only
    rw [deriv_eq_of_eqOn (hgf q) hu, hgf q u hu]
    have := hgpos q u
    linarith
  have hsuccGood : Good V S (succNode (F.freeNode l) h) := by rw [hsn]; exact hn
  obtain ⟨gj, gl, gg⟩ := gap_fields_of_adjacent h hsuccGood (by rw [hsn]; exact hgapJets)
    (by rw [hsn]; exact hgapLarge) (by rw [hsn]; exact hgapGrowth)
  have hfd : ∀ q u, startOf V q < u →
      deriv (pathLog V q (F.freeNode l)) u = deriv (pathLog V q n) u + deriv (g q) u := by
    intro q u hu
    rw [deriv_eq_of_eqOn (hf q) hu, deriv_add_smooth (pathLog_smooth V q n) (hgs q)]
  have hE : ∀ q, entering V q (F.freeNode l) = 1 := by
    intro q
    unfold entering FreePath.exceptional
    rw [V.same_exceptional q, (hrule q).uncapped]
  refine ⟨⟨Cn + Cg, max Pn ((Pc + 1) * S * S), by linarith, ?_⟩, ?_, ?_, gj, gl, gg,
    fun h' => ?_, fun hi => absurd ⟨l, rfl⟩ hi, fun h' => ?_, fun h' => ?_⟩
  · refine ((hjn.and hgjets).and ((hglarge 1).and (hn.exp_le.and hstart0))).mono
      fun q u hu ⟨⟨hj1, hj2⟩, hg1, he, hu0⟩ => ?_
    have hn1 : 1 ≤ pathLog V q n u := (Real.one_le_exp (by linarith)).trans he
    exact JetsAt.congr (hf q) hu (hj1.add hj2 hn1 hg1 (pathLog_smooth V q n) (hgs q))
  · refine hn.exp_le.mono fun q u hu he => ?_
    rw [hf q u hu]; have := hgpos q u; linarith
  · refine (hn.growth.and hgder).mono fun q u hu ⟨hg, h1, _⟩ => ?_
    simp only at hg ⊢
    rw [hfd q u hu, hf q u hu]
    have := hgpos q u
    linarith
  · -- adjacent speed
    refine ⟨1, (hgder.and (rate_le_of_le hnch hn)).mono fun q u hu ⟨⟨_, h2⟩, hr⟩ => ?_⟩
    rw [hsn, deriv_eq_of_eqOn (hgf q) hu, hgf q u hu, div_le_iff₀ (hgpos q u)]
    nlinarith [hgpos q u]
  · -- logarithmic gap bound
    refine ⟨1, (((value_le_of_le hnch hn).and hn.exp_le).and (Tail.of_eventually_index
      (s := startOf V) (((X.tuning_zero l).eventually (gt_mem_nhds one_pos))))).mono
      fun q u hu ⟨⟨hv, hen⟩, hτ1⟩ => ?_⟩
    rw [hsn, hgf q u hu, hE q]
    have hle := capFun_le_right (a := anchorOf V q) (f := pathLog V q ch) (hx0pos q) (hτpos q) u
    have h1 : 1 + g q u ≤ 2 * Real.exp (pathLog V q n u) := by
      have : τ q * Real.exp (pathLog V q ch u) ≤ Real.exp (pathLog V q n u) := by
        have h1 : Real.exp (pathLog V q ch u) ≤ Real.exp (pathLog V q n u) := Real.exp_le_exp.2 hv
        have hτ1' : τ q ≤ 1 := hτ1.le
        nlinarith [Real.exp_pos (pathLog V q ch u), hτpos q]
      have : 1 ≤ Real.exp (pathLog V q n u) :=
        Real.one_le_exp (le_trans (Real.exp_pos u).le hen)
      simp only [hg_def] at hle ⊢
      linarith
    have h2 := Real.log_le_log (by have := hgpos q u; linarith) h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
    have : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  · exact ⟨2, by norm_num, Tail.of_forall fun q u _ hlt => absurd hlt (by rw [hE q]; norm_num)⟩

end Hilbert16.PackageProofs.PathEstimates
