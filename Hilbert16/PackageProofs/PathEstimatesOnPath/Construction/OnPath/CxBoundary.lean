import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealTower
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Rules
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.TowerCompare
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.BoundaryTools
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CapJets
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxAffine
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxCapped
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxTower
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxValues
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealBoundaryChain
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealCapped
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealDependent
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Vertical control at free nodes followed by a dependent node

On the band segments the block-boundary rule reads
`log_i = (exp^[ℓ] (2 log_t))^2 + x e^(z - anchor)`. The segments are short
against the tower `T = exp^[ℓ] (2 f_t)`, so every level stays within distance
one of its real value and the jets of the tower are controlled by those of
the real tower. Source: 02-flags.tex:449–465,521–530.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

theorem cexp_sq_iterate {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ℂ) :
    (Complex.exp^[ℓ - 1]) (Complex.exp a ^ 2) = (Complex.exp^[ℓ]) (2 * a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hℓ
  rw [show 0 + n + 1 - 1 = n by omega, show 0 + n + 1 = n + 1 by omega,
    Function.iterate_succ_apply, ← Complex.exp_nat_mul]
  norm_num

theorem cexp_iterate_pred {ℓ : ℕ} (hℓ : 0 < ℓ) (z : ℂ) :
    (Complex.exp^[ℓ]) z = Complex.exp ((Complex.exp^[ℓ - 1]) z) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hℓ
  rw [show 0 + n + 1 - 1 = n by omega, show 0 + n + 1 = n + 1 by omega,
    Function.iterate_succ_apply']

theorem rexp_iterate_pred {ℓ : ℕ} (hℓ : 0 < ℓ) (x : ℝ) :
    (Real.exp^[ℓ]) x = Real.exp ((Real.exp^[ℓ - 1]) x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hℓ
  rw [show 0 + n + 1 - 1 = n by omega, show 0 + n + 1 = n + 1 by omega,
    Function.iterate_succ_apply']

set_option maxHeartbeats 2000000 in
theorem cgood_boundary (hall : ∀ i, Good V S i) (hS2 : 2 ≤ S) {l : Fin k}
    (h : (F.freeNode l).val + 1 < m)
    (hdep : succNode (F.freeNode l) h ∉ Set.range F.freeNode)
    (hcg : ∀ j, F.freeNode l < j → CGood V S j) : CGood V S (F.freeNode l) := by
  set i := F.freeNode l with hi_def
  set n := succNode i h with hn_def
  have hin : i < n := succNode_lt i h
  obtain ⟨ℓ, t, hℓ, hlinks, hlast, hrule⟩ :=
    boundary_data (X := X) (l := l) (n := n) (by simp [n, succNode, i]) hdep
  have hit : i < F.freeNode t := by rw [← hlast]; exact descendant_gt hin hlinks ℓ le_rfl
  set tt := F.freeNode t with htt
  have hct : CGood V S tt := hcg _ hit
  have hcn : CGood V S n := hcg n hin
  set x0 : ℕ → ℝ := fun q => Real.log (A.scale (X.subsequence q) i) -
    ((Real.exp^[ℓ - 1]) (A.scale (X.subsequence q) tt ^ 2)) ^ 2 with hx0_def
  have hx0 : ∀ q, 0 < x0 q := fun q => (hrule q).choose_spec.input_pos
  set T : ℕ → ℝ → ℝ := fun q u => (Real.exp^[ℓ]) (2 * pathLog V q tt u) with hT_def
  have hf : ∀ q u, startOf V q < u →
      pathLog V q i u = T q u ^ 2 + expGap (x0 q) (anchorOf V q) u := by
    intro q u hu
    rw [pathLog_boundary V (hrule q).choose_spec hu, towerFun_eq hℓ]
    rfl
  have hchain := chain_bounds hlinks hlast (fun s _ => hall _) (hall tt) ℓ hℓ le_rfl
  rw [Nat.sub_self] at hchain
  have hfnT : Tail (startOf V) (fun q u => pathLog V q n u ≤ T q u / 2) :=
    hchain.mono fun q u _ ⟨_, h2⟩ => by simpa [descendant, T] using h2
  -- the vertical identity
  set Lv : ℕ → Bool → Fin m → ℝ → ℝ → ℂ := fun q sign j u w =>
    (Complex.exp^[ℓ]) (2 * vfun V q sign j tt u w) with hLv
  have hid : Tail (startOf V) (fun q u => ∀ sign j, ∀ w ∈ segOf V q j u,
      vfun V q sign j i u w = Lv q sign j u w ^ 2 + vexp (x0 q) (u - anchorOf V q) w) := by
    refine (ratePos hall).mono fun q u hu ⟨s', hs', hsu, hpos⟩ sign j w hw => ?_
    have hE : ∀ j : Fin m, AnalyticOnNhd ℂ (fun z => ((Complex.exp^[ℓ - 1])
        (Complex.exp ((V.path q).freeLog z t) ^ 2)) ^ 2 +
        (x0 q : ℂ) * Complex.exp (z - (anchorOf V q : ℂ))) (rangeOf V q j) := by
      intro j z hz
      have h1 : AnalyticAt ℂ (fun z => Complex.exp ((V.path q).freeLog z t) ^ 2) z :=
        (analyticAt_cexp.comp (freeLog_analyticAt t hz)).pow 2
      exact ((analyticAt_cexp_iterate h1 (ℓ - 1)).pow 2).add
        (analyticAt_const.mul (analyticAt_cexp.comp (analyticAt_id.sub analyticAt_const)))
    rw [vfun_rule hs' hpos hE (fun z hz => by
      have := (hrule q).choose_spec.formula z hz
      rw [freeLog_X] at this
      rw [anchorOf_eq]; exact this) hsu hw]
    have hlog := logarithm_free (sign := sign) (mem_rangeOf hu hw) (l := t)
    simp only [Lv, vexp, vfun]
    rw [← hlog, cexp_sq_iterate hℓ,
      show (u : ℂ) + Complex.I * w - (anchorOf V q : ℂ) =
        ((u - anchorOf V q : ℝ) : ℂ) + Complex.I * w by push_cast; ring]
  -- constants
  obtain ⟨Kt, Pt, hKt, hjt⟩ := hct.vjets
  obtain ⟨Kn, Pn, hKn, hjn⟩ := hcn.vjets
  have hW : 0 < V.width := by have := V.width_large; linarith
  have hthr0 : ∀ s : ℕ, ∃ T₀ : ℝ, ∀ f, T₀ ≤ f → 32 * V.width * ((clevelConst S s (Kt, Pt)).1 * f *
      plog (clevelConst S s (Kt, Pt)).2 f) ≤ Real.exp (3 / 4 * f) :=
    fun s => eventually_cap_threshold V.width _ _
  choose Tth hTth using hthr0
  set R₀ : ℝ := ∑ s ∈ Finset.range ℓ, |Tth s| + 2 with hR₀
  have hrates0 : ∀ j : Fin m, Tail (startOf V) (fun q u => j ≤ i →
      deriv (pathLog V q i) u ≤ deriv (pathLog V q j) u) := by
    intro j
    by_cases hj : j ≤ i
    · exact (rate_le_of_le hj (hall j)).mono fun _ _ _ h _ => h
    · exact Tail.of_forall fun _ _ _ h => absurd h hj
  have hbig : Tail (startOf V) (fun q u => R₀ ≤ pathLog V q tt u) :=
    ((hall tt).exp_le.and (Tail.start_ge (tendsto_startOf V) R₀)).mono
      fun q u _ ⟨h1, h2⟩ => by have := Real.add_one_le_exp u; linarith
  have hn1t : Tail (startOf V) (fun q u => 1 ≤ pathLog V q n u) :=
    ((hall n).exp_le.and (Tail.start_ge (tendsto_startOf V) 0)).mono
      fun q u _ ⟨h1, h2⟩ => (Real.one_le_exp h2.le).trans h1
  set c := clevelConst S ℓ (Kt, Pt) with hc_def
  have hc0 : 0 ≤ c.1 := clevelConst_nonneg S ℓ hKt
  set K' : ℝ := 2 ^ S * (c.1 + Real.exp 1) ^ 2 with hK'
  set P1 := c.2 + c.2 with hP1
  set K1 := K' + 1 with hK1
  set P2 := max P1 Pn with hP2
  set K2 := (K1 + Kn) * (2 ^ P2 / (1 / 2)) with hK2
  have hK'0 : 0 ≤ K' := by positivity
  have hmain : Tail (startOf V) (fun q u => ∀ sign j, j ≤ i →
      VJ S (K1 * pathLog V q i u * plog P1 (pathLog V q i u)) (vfun V q sign j i u)
        (segOf V q j u) ∧
      VJ S (K2 * gapFun V q i n u * plog P2 (gapFun V q i n u)) (vgap V q sign j i n u)
        (segOf V q j u)) := by
    refine (((((((((ratePos hall).and hjt).and hjn).and hfnT).and (Tail.all hrates0)).and
      (rate_pos (hall i))).and (hall i).growth).and hbig).and (hid.and hn1t)).mono
      fun q u hu ⟨⟨⟨⟨⟨⟨⟨⟨⟨s', hs', hsu, hpos⟩, hvt⟩, hvn⟩, hfn⟩, hrt⟩, hipos⟩, hgr⟩, hb⟩, hi, hn1⟩ sign j hj => ?_
    simp only at hgr
    set ft := pathLog V q tt u with hft
    set fi := pathLog V q i u with hfi_def
    set fn := pathLog V q n u with hfn_def
    set Tq := T q u with hTq
    set x := expGap (x0 q) (anchorOf V q) u with hx_def
    have hxpos : 0 < x := expGap_pos (hx0 q) _ u
    have hsum0 : 0 ≤ ∑ s ∈ Finset.range ℓ, |Tth s| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hft2 : 2 ≤ ft := le_trans (by linarith) hb
    have hTge : 2 * ft ≤ Tq := exp_iter_ge (2 * ft) ℓ
    have hT4 : 4 ≤ Tq := by linarith
    have hfi : fi = Tq ^ 2 + x := hf q u hu
    have hTT : Tq ≤ Tq ^ 2 := by nlinarith
    have hT2fi : Tq ^ 2 ≤ fi := by linarith
    have hU := isOpen_segOf (V := V) q j u
    have hjpos := hpos j u hsu
    have h0 : (0 : ℝ) ∈ segOf V q j u := zero_mem_segOf hjpos
    -- short segments
    have hwT : ∀ w ∈ segOf V q j u, |w| * Tq ≤ V.width := by
      intro w hw
      have hwle := abs_le_of_seg hw (hrt j hj) hipos
      have h1 : |w| * deriv (pathLog V q i) u ≤ V.width := by rwa [le_div_iff₀ hipos] at hwle
      have h2 : Tq ≤ deriv (pathLog V q i) u := by nlinarith
      nlinarith [abs_nonneg w]
    -- the doubled child logarithm
    have hgs : VSm (fun w => 2 * vfun V q sign j tt u w) (segOf V q j u) :=
      (vfun_smooth sign tt hu).const_mul 2
    have hvt' := hvt sign j (hj.trans hit.le)
    have hft1 : 1 ≤ ft := by linarith
    have hg : VJ S (Kt * (2 * ft) * plog Pt (2 * ft)) (fun w => 2 * vfun V q sign j tt u w)
        (segOf V q j u) := by
      refine (hvt'.const_mul hU (vfun_smooth sign tt hu) 2).mono ?_
      have hp := plog_mono hft1 (show ft ≤ 2 * ft by linarith) Pt
      calc ‖(2 : ℂ)‖ * (Kt * ft * plog Pt ft) = Kt * (2 * ft) * plog Pt ft := by
            rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; ring
        _ ≤ Kt * (2 * ft) * plog Pt (2 * ft) := mul_le_mul_of_nonneg_left hp (by positivity)
    have hg0 : (fun w => 2 * vfun V q sign j tt u w) 0 = ((2 * ft : ℝ) : ℂ) := by
      show 2 * vfun V q sign j tt u 0 = _
      rw [vfun_zero hu hjpos tt]; push_cast; ring
    have hthr : ∀ s < ℓ, V.width * ((clevelConst S s (Kt, Pt)).1 * (Real.exp^[s]) (2 * ft) *
        plog (clevelConst S s (Kt, Pt)).2 ((Real.exp^[s]) (2 * ft))) ≤
          Real.exp ((Real.exp^[s]) (2 * ft)) := by
      intro s hs
      set R := (Real.exp^[s]) (2 * ft)
      have hR : 2 * ft ≤ R := exp_iter_ge _ s
      have hTs : Tth s ≤ R := by
        have := Finset.single_le_sum (f := fun s => |Tth s|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 hs)
        have := le_abs_self (Tth s)
        simp only at *
        linarith
      have h1 := hTth s R hTs
      have hR1 : 1 ≤ R := by linarith
      have hX0 : 0 ≤ (clevelConst S s (Kt, Pt)).1 * R * plog (clevelConst S s (Kt, Pt)).2 R := by
        have := clevelConst_nonneg S s (P := Pt) hKt
        have := plog_nonneg hR1 (clevelConst S s (Kt, Pt)).2
        positivity
      have h2 : Real.exp (3 / 4 * R) ≤ Real.exp R := Real.exp_le_exp.2 (by linarith)
      nlinarith
    have hcl := clevel_bounds (ρ := segR V q j u) (by omega : 1 ≤ S) hgs
      (by linarith : (1 : ℝ) ≤ 2 * ft) hKt hg hg0 h0 hwT hthr
    have hvL : VJ S (c.1 * Tq * plog c.2 Tq) (Lv q sign j u) (segOf V q j u) := (hcl ℓ le_rfl).1
    have hre := (hcl (ℓ - 1) (by omega)).2 (by omega)
    have hsL : VSm (Lv q sign j u) (segOf V q j u) := VSm.cexp_iterate hgs ℓ
    have hnorm : ∀ w ∈ segOf V q j u, ‖Lv q sign j u w‖ ≤ Real.exp 1 * Tq := by
      intro w hw
      show ‖(Complex.exp^[ℓ]) (2 * vfun V q sign j tt u w)‖ ≤ _
      rw [cexp_iterate_pred hℓ, Complex.norm_exp]
      have e1 : Tq = Real.exp ((Real.exp^[ℓ - 1]) (2 * ft)) := rexp_iterate_pred hℓ _
      rw [e1, ← Real.exp_add, add_comm 1]
      exact Real.exp_le_exp.2 (hre w hw)
    have hTp : 1 ≤ plog c.2 Tq := one_le_plog (by linarith) _
    set M := c.1 * Tq * plog c.2 Tq with hM
    have hM0 : 0 ≤ M := by positivity
    have hsq := hvL.mul hU hvL hsL hsL hnorm hnorm hM0 hM0
    have hnode0 := hsq.add hU (vexp_jets (S := S) (x0 q) (u - anchorOf V q) (segOf V q j u))
      (hsL.mul hsL) (vexp_smooth _ _ _)
    have hnode : VJ S (K1 * fi * plog P1 fi) (vfun V q sign j i u) (segOf V q j u) := by
      refine (hnode0.congr hU (fun w hw => by rw [hi sign j w hw, sq])).mono ?_
      have hfi1 : 1 ≤ fi := by nlinarith
      have hMe : M + Real.exp 1 * Tq ≤ (c.1 + Real.exp 1) * Tq * plog c.2 Tq := by
        have : Real.exp 1 * Tq ≤ Real.exp 1 * Tq * plog c.2 Tq :=
          le_mul_of_one_le_right (by positivity) hTp
        calc M + Real.exp 1 * Tq ≤ M + Real.exp 1 * Tq * plog c.2 Tq := by linarith
          _ = (c.1 + Real.exp 1) * Tq * plog c.2 Tq := by rw [hM]; ring
      have hMe0 : 0 ≤ M + Real.exp 1 * Tq := by positivity
      have hs1 : (M + Real.exp 1 * Tq) * (M + Real.exp 1 * Tq) ≤
          (c.1 + Real.exp 1) ^ 2 * Tq ^ 2 * plog P1 Tq := by
        have := mul_self_le_mul_self hMe0 hMe
        rw [hP1, plog_add]
        nlinarith
      have hs2 : (c.1 + Real.exp 1) ^ 2 * Tq ^ 2 * plog P1 Tq ≤
          (c.1 + Real.exp 1) ^ 2 * fi * plog P1 fi :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT2fi (by positivity))
          (plog_mono (by linarith) (by linarith) _) (plog_nonneg (by linarith) _) (by positivity)
      have hpfi := one_le_plog hfi1 P1
      have hx : |x0 q| * Real.exp (u - anchorOf V q) = x := by
        rw [abs_of_pos (hx0 q)]; rfl
      rw [hx]
      have hxfi : x ≤ fi * plog P1 fi := by nlinarith
      calc 2 ^ S * ((M + Real.exp 1 * Tq) * (M + Real.exp 1 * Tq)) + x
          ≤ 2 ^ S * ((c.1 + Real.exp 1) ^ 2 * fi * plog P1 fi) + fi * plog P1 fi := by
            have := mul_le_mul_of_nonneg_left (hs1.trans hs2) (show (0 : ℝ) ≤ 2 ^ S by positivity)
            linarith
        _ = K1 * fi * plog P1 fi := by simp only [hK1, hK']; ring
    refine ⟨hnode, ?_⟩
    -- the gap
    have hvn' := hvn sign j (hj.trans hin.le)
    have hgap0 := hnode.sub hU hvn' (vfun_smooth sign i hu) (vfun_smooth sign n hu)
    have hfnfi : fn ≤ fi := by linarith
    have hgap : gapFun V q i n u = fi - fn := rfl
    have hfi1 : 1 ≤ fi := by nlinarith
    refine hgap0.mono ?_
    rw [hgap]
    have hG2 : 1 / 2 * fi ≤ fi - fn := by nlinarith
    have hG1 : 1 / (1 / 2) ≤ fi - fn := by nlinarith
    have hsc := plog_scale (P := P2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hG2 hfi1 hG1
    have e1 : K1 * fi * plog P1 fi ≤ K1 * fi * plog P2 fi :=
      mul_le_mul_of_nonneg_left (plog_mono_pow hfi1 (le_max_left _ _)) (by positivity)
    have e2 : Kn * fn * plog Pn fn ≤ Kn * fi * plog P2 fi :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfnfi hKn)
        ((plog_mono_pow hn1 (le_max_right _ _)).trans (plog_mono hn1 hfnfi _))
        (plog_nonneg hn1 _) (by positivity)
    calc K1 * fi * plog P1 fi + Kn * fn * plog Pn fn
        ≤ (K1 + Kn) * (fi * plog P2 fi) := by nlinarith
      _ ≤ (K1 + Kn) * (2 ^ P2 / (1 / 2) * ((fi - fn) * plog P2 (fi - fn))) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = K2 * (fi - fn) * plog P2 (fi - fn) := by simp only [hK2]; ring
  refine ⟨⟨K1, P1, by positivity, hmain.mono fun q u _ hq sign j hj => (hq sign j hj).1⟩, ?_⟩
  exact cgaps_of_adjacent h (hall i) hcn
    ⟨K2, P2, by positivity, hmain.mono fun q u _ hq sign j hj => (hq sign j hj).2⟩ (hall _)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
