import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Rules
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxValues
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealDependent
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Vertical control at the last node and at uncapped free nodes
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

/-- A rotating exponential `c e^(α + i w)`. -/
def vexp (c α : ℝ) : ℝ → ℂ := fun w => (c : ℂ) * Complex.exp ((α : ℂ) + Complex.I * w)

theorem vexp_smooth (c α : ℝ) (U : Set ℝ) : VSm (vexp c α) U := fun n =>
  (contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)))).contDiffOn

theorem iteratedDeriv_vexp (c α : ℝ) (r : ℕ) :
    iteratedDeriv r (vexp c α) = fun w => Complex.I ^ r * vexp c α w := by
  induction r with
  | zero => funext w; simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    have h1 : HasDerivAt (fun w : ℝ => (α : ℂ) + Complex.I * w) Complex.I w := by
      have := ((hasDerivAt_id w).ofReal_comp).const_mul Complex.I
      simpa using this.const_add (α : ℂ)
    have h2 := (h1.cexp.const_mul (c : ℂ)).const_mul (Complex.I ^ r)
    rw [show (fun w => Complex.I ^ r * vexp c α w) =
      fun w : ℝ => Complex.I ^ r * ((c : ℂ) * Complex.exp ((α : ℂ) + Complex.I * (w : ℂ))) from rfl,
      h2.deriv]
    simp only [vexp]; ring

theorem norm_vexp (c α w : ℝ) : ‖vexp c α w‖ = |c| * Real.exp α := by
  simp only [vexp, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 1
  simp

theorem vexp_jets (c α : ℝ) (U : Set ℝ) : VJ S (|c| * Real.exp α) (vexp c α) U := by
  intro w _ r _ _
  rw [iteratedDeriv_vexp, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_vexp]

/-- Far out on every path, all band rates are positive beyond a point before `u`. -/
theorem ratePos (hall : ∀ i, Good V S i) :
    Tail (startOf V) (fun q u => ∃ s', startOf V q ≤ s' ∧ s' < u ∧
      ∀ j : Fin m, ∀ u', s' < u' → 0 < (V.path q).rate j u') := by
  intro q
  obtain ⟨M, hM⟩ := Tail.all (fun j => rate_pos (hall j)) q
  exact ⟨M, fun u hu hMu => ⟨max M (startOf V q), le_max_right _ _, max_lt hMu hu,
    fun j u' hu' => hM u' ((le_max_right _ _).trans_lt hu') ((le_max_left _ _).trans_lt hu') j⟩⟩

/-- A rule identity on the explicit domain gives the vertical identity. -/
theorem vfun_rule {q : ℕ} {s' : ℝ} (hs : startOf V q ≤ s')
    (hpos : ∀ j : Fin m, ∀ u, s' < u → 0 < (V.path q).rate j u)
    {l : Fin k} {E : ℂ → ℂ} (hE : ∀ j : Fin m, AnalyticOnNhd ℂ E (rangeOf V q j))
    (hX : ∀ z ∈ (X.path q).domain, (V.path q).freeLog z l = E z) {sign : Bool} {j : Fin m}
    {u w : ℝ} (hu : s' < u) (hw : w ∈ segOf V q j u) :
    vfun V q sign j (F.freeNode l) u w = E ((u : ℂ) + Complex.I * w) := by
  have hu' : startOf V q < u := lt_of_le_of_lt hs hu
  have hz := mem_rangeOf hu' hw
  rw [vfun, logarithm_free hz]
  exact freeLog_eqOn_range hs (hpos j) ((hE j).mono inter_subset_left) hX _ hz
    (by rw [point_re]; exact hu)

theorem freeLog_analyticAt {q : ℕ} {j : Fin m} (l : Fin k) {z : ℂ} (hz : z ∈ rangeOf V q j) :
    AnalyticAt ℂ (fun z => (V.path q).freeLog z l) z :=
  analyticAt_pi_iff.1 ((V.path q).freeLog_analytic z (V.path_domain q (first_le V q) j hz)) l

theorem cgood_last (hall : ∀ i, Good V S i) {l : Fin k} (hl : (F.freeNode l).val + 1 = m) :
    CGood V S (F.freeNode l) := by
  refine ⟨⟨1, 0, zero_le_one, (ratePos hall).mono fun q u hu ⟨s', hs', hsu, hpos⟩ sign j _ => ?_⟩, fun l' hl' => ?_⟩
  · have hid : ∀ w ∈ segOf V q j u, vfun V q sign j (F.freeNode l) u w = vexp 1 u w := by
      intro w hw
      rw [vfun_rule hs' hpos (E := Complex.exp) (fun j => analyticOnNhd_cexp)
        (fun z hz => by rw [← freeLog_X]; exact (rule_last (X.rules q l) hl).1 z hz) hsu hw]
      simp [vexp]
    have hj := vexp_jets (S := S) 1 u (segOf V q j u)
    intro w hw r h1 h2
    rw [(Set.EqOn.iteratedDeriv_of_isOpen hid (isOpen_segOf q j u) r) hw]
    refine (hj w hw r h1 h2).trans (le_of_eq ?_)
    rw [pathLog_last V hl hu]; simp [plog]
  · exfalso; have := l'.isLt; simp only [Fin.lt_def] at hl'; omega

theorem cgood_uncapped (hall : ∀ i, Good V S i) {l next : Fin k}
    (hnext : (F.freeNode next).val = (F.freeNode l).val + 1)
    (hcap : ¬ ∃ d c, CapOwner A (F.freeNode l) d c) (hn : CGood V S (F.freeNode next)) :
    CGood V S (F.freeNode l) := by
  have h : (F.freeNode l).val + 1 < m := by have := (F.freeNode next).isLt; omega
  have hsn : succNode (F.freeNode l) h = F.freeNode next := Fin.ext (by simp [succNode, hnext])
  set gap : ℕ → ℝ := fun q => gapAt A (X.subsequence q) (F.freeNode l) (F.freeNode next)
  have hgap_pos : ∀ q, 0 < gap q := fun q => (rule_uncapped (X.rules q l) hnext hcap).1
  have hlt : F.freeNode l < F.freeNode next := by rw [← hsn]; exact succNode_lt _ h
  -- the vertical identity
  have hid : Tail (startOf V) (fun q u => ∀ sign j, ∀ w ∈ segOf V q j u,
      vfun V q sign j (F.freeNode l) u w = vfun V q sign j (F.freeNode next) u w +
        vexp (gap q) (u - anchorOf V q) w) := by
    refine (ratePos hall).mono fun q u hu ⟨s', hs', hsu, hpos⟩ sign j w hw => ?_
    have hE : ∀ j : Fin m, AnalyticOnNhd ℂ (fun z => (V.path q).freeLog z next +
        (gap q : ℂ) * Complex.exp (z - (anchorOf V q : ℂ))) (rangeOf V q j) := by
      intro j z hz
      exact (freeLog_analyticAt next hz).add (analyticAt_const.mul
        (analyticAt_cexp.comp (analyticAt_id.sub analyticAt_const)))
    rw [vfun_rule hs' hpos hE (fun z hz => by
      have := (rule_uncapped (X.rules q l) hnext hcap).2.2 z hz
      rw [freeLog_X] at this
      rw [anchorOf_eq]; exact this) hsu hw]
    rw [vfun, logarithm_free (mem_rangeOf hu hw)]
    simp only [vexp]
    congr 2
    push_cast; ring_nf
  obtain ⟨Kn, Pn, hKn, hjn⟩ := hn.vjets
  have hgf : ∀ q u, startOf V q < u → gapFun V q (F.freeNode l) (F.freeNode next) u =
      gap q * Real.exp (u - anchorOf V q) := by
    intro q u hu; simp only [gapFun]; rw [pathLog_uncapped V hnext hcap hu]; simp [expGap, gap]
  refine ⟨⟨Kn + 1, Pn, by linarith, ((hjn.and hid).and ((hall (F.freeNode next)).exp_le.and
      (Tail.start_ge (tendsto_startOf V) 0))).mono fun q u hu ⟨⟨hv, hi⟩, he, hu0⟩ sign j hj => ?_⟩,
    ?_⟩
  · have hjn' := hv sign j (hj.trans hlt.le)
    have hsum := hjn'.add (isOpen_segOf q j u) (vexp_jets (S := S) (gap q) (u - anchorOf V q) _)
      (vfun_smooth sign _ hu) (vexp_smooth _ _ _)
    have heq : EqOn (vfun V q sign j (F.freeNode l) u)
        (fun w => vfun V q sign j (F.freeNode next) u w + vexp (gap q) (u - anchorOf V q) w)
        (segOf V q j u) := fun w hw => hi sign j w hw
    intro w hw r h1 h2
    rw [heq.iteratedDeriv_of_isOpen (isOpen_segOf q j u) r hw]
    refine (hsum w hw r h1 h2).trans ?_
    have hf := pathLog_uncapped V hnext hcap hu
    have hn1 : 1 ≤ pathLog V q (F.freeNode next) u := (Real.one_le_exp hu0.le).trans he
    set fn := pathLog V q (F.freeNode next) u
    set x := gap q * Real.exp (u - anchorOf V q)
    have hx : 0 < x := mul_pos (hgap_pos q) (Real.exp_pos _)
    have hfl : pathLog V q (F.freeNode l) u = fn + x := by rw [hf]; simp [expGap, x, gap]
    rw [hfl, abs_of_pos (hgap_pos q)]
    have hpl := plog_mono hn1 (show fn ≤ fn + x by linarith) Pn
    have hp1 := one_le_plog (show 1 ≤ fn + x by linarith) Pn
    have := plog_nonneg hn1 Pn
    have e1 : Kn * fn * plog Pn fn ≤ Kn * (fn + x) * plog Pn (fn + x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hKn) hpl (by positivity) (by positivity)
    have e2 : gap q * Real.exp (u - anchorOf V q) ≤ 1 * (fn + x) * plog Pn (fn + x) := by
      nlinarith
    linarith
  · have hadj : ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j,
        j ≤ F.freeNode l → VJ S (K * gapFun V q (F.freeNode l) (succNode (F.freeNode l) h) u *
          plog P (gapFun V q (F.freeNode l) (succNode (F.freeNode l) h) u))
          (vgap V q sign j (F.freeNode l) (succNode (F.freeNode l) h) u) (segOf V q j u)) := by
      refine ⟨1, 0, zero_le_one, hid.mono fun q u hu hi sign j _ => ?_⟩
      rw [hsn]
      have heq : EqOn (vgap V q sign j (F.freeNode l) (F.freeNode next) u)
          (vexp (gap q) (u - anchorOf V q)) (segOf V q j u) := by
        intro w hw; simp only [vgap]; rw [hi sign j w hw]; ring
      intro w hw r h1 h2
      rw [heq.iteratedDeriv_of_isOpen (isOpen_segOf q j u) r hw, hgf q u hu]
      refine ((vexp_jets (S := S) (gap q) (u - anchorOf V q) _) w hw r h1 h2).trans (le_of_eq ?_)
      rw [abs_of_pos (hgap_pos q)]; simp [plog]
    exact cgaps_of_adjacent h (hall _) (by rw [hsn]; exact hn) hadj (hall _)

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
