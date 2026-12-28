import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.FreeColumnDescent
import Hilbert16.CleanRoom.Calculus.FreeColumnJets
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.PackageProofs.PathEstimates.Construction.CxAffine
import Hilbert16.PackageProofs.PathEstimates.Construction.CxGood
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
/-! # Two vertical jets of a whole band determination at one column

The dependent logarithms of a determination are affine exponential sums of later logarithms and
of a background. On the angular segment of a band the two vertical jets of all retained nodes
and of all signed gaps have polylogarithmic size. The background is only asked to have two
bounded vertical jets on the segment and the real first jet at its centre, so it may be the
smooth composition with an implicit graph.
Source: `02-flags.tex:338–364,389–424,495–552`; `04-calculus.tex:46–57,839–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates

/-- The constant of the two jets of an exponential of a controlled logarithm. -/
def expJetConst (K : ℝ) : ℝ := Real.exp 1 * (((2 : ℕ).factorial : ℝ) * 4 ^ 2 * (1 + K) ^ 2)

/-- The constant of the two jets of an affine exponential sum with leading coefficient at `c`. -/
def affineJetConst {m : ℕ} (a : Fin m → ℝ) (c : Fin m) (K M : ℝ) (q : ℕ) : ℝ :=
  (∑ j, |a j|) * (expJetConst K * (2 ^ ((q + 1) * 2) / min (a c / 4) 1)) + M

theorem expJetConst_nonneg {K : ℝ} : 0 ≤ expJetConst K := by unfold expJetConst; positivity

theorem affineJetConst_nonneg {m : ℕ} {a : Fin m → ℝ} {c : Fin m} {K M : ℝ} {q : ℕ} (pos : 0 < a c) (hM : 0 ≤ M) :
    0 ≤ affineJetConst a c K M q := by
  have : 0 < min (a c / 4) 1 := lt_min (by positivity) one_pos
  have := expJetConst_nonneg (K := K)
  unfold affineJetConst
  positivity

/-- An affine exponential sum of controlled logarithms is controlled by its own value.
Source: `02-flags.tex:409–424,508–518`. -/
theorem affine_vertical_jets {m : ℕ} {a : Fin m → ℝ} {c : Fin m} (positive : 0 < a c) (before : ∀ j, j < c → a j = 0)
    {K M Z : ℝ} {q : ℕ} (hK : 0 ≤ K) (hM : 0 ≤ M) {ρ : ℝ} {f : Fin m → ℝ} {V : Fin m → ℝ → ℂ} {β : ℝ → ℂ}
    (one : ∀ j, c ≤ j → 1 ≤ f j) (order : ∀ j, c ≤ j → f j ≤ f c)
    (lead : a c * Real.exp (f c) / 4 ≤ Z) (large : 1 / min (a c / 4) 1 ≤ Z) (Z1 : 1 ≤ Z)
    (smooth : ∀ j, c ≤ j → VSm (V j) (Ioo (-ρ) ρ))
    (jets : ∀ j, c ≤ j → VJ 2 (K * f j * plog q (f j)) (V j) (Ioo (-ρ) ρ))
    (near : ∀ j, c ≤ j → ∀ w ∈ Ioo (-ρ) ρ, (V j w).re ≤ f j + 1)
    (βsmooth : VSm β (Ioo (-ρ) ρ)) (βjets : VJ 2 M β (Ioo (-ρ) ρ)) :
    VSm (fun w => (∑ j, (a j : ℂ) * Complex.exp (V j w)) + β w) (Ioo (-ρ) ρ) ∧
      VJ 2 (affineJetConst a c K M q * Z * plog ((q + 1) * 2) Z)
        (fun w => (∑ j, (a j : ℂ) * Complex.exp (V j w)) + β w) (Ioo (-ρ) ρ) := by
  have U : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  let term (j : Fin m) : ℝ → ℂ := fun w => (a j : ℂ) * Complex.exp (V j w)
  let e := (q + 1) * 2
  let lam := min (a c / 4) 1
  have lam0 : 0 < lam := lt_min (by positivity) one_pos
  have vanish (j : Fin m) (hj : j < c) : term j = fun _ => 0 := by
    funext w; simp [term, before j hj]
  have termSmooth (j : Fin m) : VSm (term j) (Ioo (-ρ) ρ) := by
    rcases lt_or_ge j c with h | h
    · rw [vanish j h]; exact VSm.const 0
    · exact (smooth j h).cexp.const_mul _
  let size := expJetConst K * (Real.exp (f c) * plog e (Real.exp (f c)))
  have Zc1 : 1 ≤ Real.exp (f c) := Real.one_le_exp (zero_le_one.trans (one c le_rfl))
  have size0 : 0 ≤ size := mul_nonneg expJetConst_nonneg (mul_nonneg (Real.exp_pos _).le (plog_nonneg Zc1 _))
  have termJets (j : Fin m) : VJ 2 (|a j| * size) (term j) (Ioo (-ρ) ρ) := by
    rcases lt_or_ge j c with h | h
    · rw [vanish j h]
      exact (VJ.zero _).mono (mul_nonneg (abs_nonneg _) size0)
    · have base := (vexp_term U hK (one j h) (jets j h) (smooth j h) (near j h)).const_mul U (smooth j h).cexp (a j : ℂ)
      refine base.mono ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have Zj1 : 1 ≤ Real.exp (f j) := Real.one_le_exp (zero_le_one.trans (one j h))
      have le : Real.exp (f j) ≤ Real.exp (f c) := Real.exp_le_exp.mpr (order j h)
      have product := mul_le_mul le (plog_mono Zj1 le e) (plog_nonneg Zj1 e) (Real.exp_pos _).le
      have scaled := mul_le_mul_of_nonneg_left product (expJetConst_nonneg (K := K))
      calc
        _ = expJetConst K * (Real.exp (f j) * plog e (Real.exp (f j))) := by unfold expJetConst; ring
        _ ≤ _ := scaled
  have sum := (VJ.sum Finset.univ U (fun j _ => termJets j) termSmooth).add U βjets (VSm.sum _ termSmooth) βsmooth
  refine ⟨(VSm.sum _ termSmooth).add βsmooth, sum.mono ?_⟩
  have scale := plog_scale (P := e) lam0 (min_le_right _ _)
    (show lam * Real.exp (f c) ≤ Z from (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
      (by linarith only [lead])) Zc1 large
  have mass : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have main := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left scale (expJetConst_nonneg (K := K))) mass
  have rest : M ≤ M * (Z * plog e Z) := by
    have : 1 ≤ Z * plog e Z := by have := one_le_plog Z1 e; nlinarith only [this, Z1]
    exact le_mul_of_one_le_right hM this
  rw [← Finset.sum_mul]
  calc
    _ ≤ (∑ j, |a j|) * (expJetConst K * (2 ^ e / lam * (Z * plog e Z))) + M * (Z * plog e Z) := add_le_add main rest
    _ = _ := by unfold affineJetConst; ring

variable {m k : ℕ} {F : FlagSignature m k}

/-- The real data of a whole flag at one column. Source: `02-flags.tex:366–387,409–505`. -/
structure RealColumn (P : FreePath F) (u floor C : ℝ) (p : ℕ) : Prop where
  free : FreeColumn P u floor C p
  value : ∀ i, floor ≤ P.referenceLog i u
  gap : ∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u
  rate : ∀ i, P.referenceLog i u / 2 ≤ P.rate i u
  order : ∀ i j, i ≤ j → P.rate j u ≤ P.rate i u
  lead : ∀ i c, LeadingChild F i c → F.coefficient i c * P.scale c u / 4 ≤ P.referenceLog i u
  adjacent : ∀ i j, j.val = i.val + 1 → PreparedAdjacentGapScale P i j u

theorem RealColumn.mono {P : FreePath F} {u floor C : ℝ} {p : ℕ} (h : RealColumn P u floor C p) {floor' : ℝ}
    (le : floor' ≤ floor) : RealColumn P u floor' C p :=
  { h with
    free := h.free.mono le
    value := fun i => le.trans (h.value i)
    gap := fun i j o => le.trans (h.gap i j o) }

/-- The vertical traces of one determination on the segment of a band: the retained free nodes
follow the free path and the retained dependent nodes follow their rows with a background
whose real first jet is that of the reference.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,141–173`. -/
structure BandTrace (P : FreePath F) (u : ℝ) (band : Fin m) (M : ℝ) (V β : Fin m → ℝ → ℂ) : Prop where
  free : ∀ l : Fin k, band ≤ F.freeNode l → EqOn (V (F.freeNode l)) (freeTrace P u l) (nodeSegment P u band)
  dependent : ∀ i, band ≤ i → i ∉ range F.freeNode → ∀ w ∈ nodeSegment P u band,
    V i w = (∑ j, (F.coefficient i j : ℂ) * Complex.exp (V j w)) + β i w
  smooth : ∀ i, band ≤ i → VSm (β i) (nodeSegment P u band)
  jets : ∀ i, band ≤ i → VJ 2 M (β i) (nodeSegment P u band)
  value : ∀ i, band ≤ i → β i 0 = (P.referenceBackground u i : ℂ)
  first : ∀ i, band ≤ i → deriv (β i) 0 = Complex.I * ((deriv (fun t => P.referenceBackground t i) u : ℝ) : ℂ)

/-- All retained logarithms of a band determination and all their signed gaps have two
controlled vertical jets on the segment of the band.
Source: `02-flags.tex:338–364,389–424,495–552`. -/
theorem bandTrace_jets (F : FlagSignature m k) {C M : ℝ} (hC : 1 ≤ C) (hM : 0 ≤ M) (p : ℕ) :
    ∃ (floor K : ℝ) (q : ℕ), 1 ≤ floor ∧ 0 ≤ K ∧ ∀ (P : FreePath F) (u : ℝ), FollowsFreeRules P →
      RealColumn P u floor C p → ∀ (band : Fin m) (V β : Fin m → ℝ → ℂ), BandTrace P u band M V β →
        ∀ i, band ≤ i → VSm (V i) (nodeSegment P u band) ∧
          VJ 2 (K * P.referenceLog i u * plog q (P.referenceLog i u)) (V i) (nodeSegment P u band) ∧
          V i 0 = (P.referenceLog i u : ℂ) ∧ deriv (V i) 0 = Complex.I * (P.rate i u : ℂ) ∧
          ∀ j, i < j → VJ 2 (K * (P.referenceLog i u - P.referenceLog j u) *
              plog q (P.referenceLog i u - P.referenceLog j u)) (fun w => V i w - V j w) (nodeSegment P u band) := by
  classical
  obtain ⟨floorf, Kf, qf, onef, nonnegf, freeJets⟩ := freeColumn_jets F hC p
  -- the nodes, by descent
  have nodes : ∀ depth : ℕ, ∃ (floor K : ℝ) (q : ℕ), 1 ≤ floor ∧ 0 ≤ K ∧ ∀ (P : FreePath F) (u : ℝ),
      FollowsFreeRules P → RealColumn P u floor C p → ∀ (band : Fin m) (V β : Fin m → ℝ → ℂ),
        BandTrace P u band M V β → ∀ i, band ≤ i → m - i.val ≤ depth → VSm (V i) (nodeSegment P u band) ∧
          VJ 2 (K * P.referenceLog i u * plog q (P.referenceLog i u)) (V i) (nodeSegment P u band) ∧
          V i 0 = (P.referenceLog i u : ℂ) ∧ deriv (V i) 0 = Complex.I * (P.rate i u : ℂ) := by
    intro depth
    induction depth with
    | zero =>
      refine ⟨1, 0, 0, le_rfl, le_rfl, ?_⟩
      intro P u _ _ band V β _ i _ deep
      exact (by have := i.isLt; omega : False).elim
    | succ depth ih =>
      obtain ⟨floor₀, K₀, q₀, one₀, nonneg₀, older⟩ := ih
      obtain ⟨close, slow⟩ := eventually_plog_div_le (4 * (8 + 1) ^ 2 * K₀ + 1) q₀ (show (0 : ℝ) < 1 / 8 by norm_num)
      let row (x : Fin m × Fin m) : ℝ :=
        if 0 < F.coefficient x.1 x.2 then affineJetConst (F.coefficient x.1) x.2 K₀ M q₀ else 0
      let cut (x : Fin m × Fin m) : ℝ := if 0 < F.coefficient x.1 x.2 then 1 / min (F.coefficient x.1 x.2 / 4) 1 else 0
      have row0 (x : Fin m × Fin m) : 0 ≤ row x := by
        dsimp only [row]
        split
        · exact affineJetConst_nonneg ‹_› hM
        · exact le_rfl
      have cut0 (x : Fin m × Fin m) : 0 ≤ cut x := by
        dsimp only [cut]
        split
        · have : 0 < min (F.coefficient x.1 x.2 / 4) 1 := lt_min (by linarith [‹0 < F.coefficient x.1 x.2›]) one_pos
          positivity
        · exact le_rfl
      have rows0 : 0 ≤ ∑ x, row x := Finset.sum_nonneg fun x _ => row0 x
      have cuts0 : 0 ≤ ∑ x, cut x := Finset.sum_nonneg fun x _ => cut0 x
      let floor := 2 + floor₀ + floorf + |close| + ∑ x, cut x
      let K := K₀ + Kf + ∑ x, row x
      let q := q₀ + qf + (q₀ + 1) * 2
      refine ⟨floor, K, q, by dsimp only [floor]; linarith only [one₀, onef, abs_nonneg close, cuts0], by positivity, ?_⟩
      intro P u rules column band V β trace i kept deep
      have column₀ : RealColumn P u floor₀ C p :=
        column.mono (by dsimp only [floor]; linarith only [onef, abs_nonneg close, cuts0])
      have columnf : FreeColumn P u floorf C p :=
        column.free.mono (by dsimp only [floor]; linarith only [one₀, abs_nonneg close, cuts0])
      have past := column.free.started
      have f2 (j : Fin m) : 2 ≤ P.referenceLog j u := by
        refine le_trans ?_ (column.value j)
        dsimp only [floor]
        linarith only [one₀, onef, abs_nonneg close, cuts0]
      have f1 (j : Fin m) : 1 ≤ P.referenceLog j u := by linarith only [f2 j]
      have Lpos (j : Fin m) : 0 < P.rate j u := by have := column.rate j; linarith only [this, f1 j]
      have ρpos : 0 < 8 / P.rate band u := div_pos (by norm_num) (Lpos band)
      have short (j : Fin m) (h : band ≤ j) : 8 / P.rate band u ≤ 8 / P.rate j u :=
        div_le_div_of_nonneg_left (by norm_num) (Lpos j) (column.order band j h)
      have zero : (0 : ℝ) ∈ nodeSegment P u band := ⟨by linarith only [ρpos], ρpos⟩
      have U : IsOpen (nodeSegment P u band) := isOpen_Ioo
      by_cases previous : m - i.val ≤ depth
      · obtain ⟨a, b, c⟩ := older P u rules column₀ band V β trace i kept previous
        refine ⟨a, b.mono (polylog_mono nonneg₀ ?_ ?_ (f1 i)), c⟩
        · dsimp only [K]; linarith only [nonnegf, rows0]
        · dsimp only [q]; omega
      by_cases free : i ∈ range F.freeNode
      · obtain ⟨l, rfl⟩ := free
        have eq := trace.free l kept
        have sub : nodeSegment P u band ⊆ nodeSegment P u (F.freeNode l) :=
          Ioo_subset_Ioo (neg_le_neg (short _ kept)) (short _ kept)
        have jets := (freeJets P u rules columnf l).1
        refine ⟨fun n => ((freeTrace_smooth P rules u l _) n).congr eq, ?_, ?_, ?_⟩
        · refine VJ.congr U eq (VJ.mono (fun w hw => jets w (sub hw)) (polylog_mono nonnegf ?_ ?_ (f1 _)))
          · dsimp only [K]; linarith only [nonneg₀, rows0]
          · dsimp only [q]; omega
        · rw [eq zero]; exact freeTrace_zero P past l
        · rw [(eq.eventuallyEq_of_mem (U.mem_nhds zero)).deriv_eq]
          exact freeTrace_deriv_zero P rules past l
      · obtain ⟨c, after, positive, removed⟩ := F.leading i free
        have child : LeadingChild F i c := ⟨free, after, positive, removed⟩
        have later (j : Fin m) (h : c ≤ j) := older P u rules column₀ band V β trace j
          (kept.trans (after.le.trans h)) (by have := Fin.lt_def.mp (after.trans_le h); have := j.isLt; omega)
        have order (j : Fin m) (h : c ≤ j) : P.referenceLog j u ≤ P.referenceLog c u := by
          rcases h.lt_or_eq with strict | same
          · have := column.gap c j strict
            have : 0 ≤ floor := by dsimp only [floor]; linarith only [one₀, onef, abs_nonneg close, cuts0]
            linarith
          · rw [same]
        have near (j : Fin m) (h : c ≤ j) (w : ℝ) (hw : w ∈ nodeSegment P u band) :
            (V j w).re ≤ P.referenceLog j u + 1 := by
          obtain ⟨s, jt, v, d⟩ := later j h
          have bound := (trace_close nonneg₀ (f1 j) (column.rate j) (slow _ (le_trans (by
            dsimp only [floor]; linarith only [one₀, onef, le_abs_self close, cuts0]) (column.value j))) ρpos
            (short j (kept.trans (after.le.trans h))) s jt v d w hw).1
          linarith only [(abs_le.mp bound).2]
        have cutBound : 1 / min (F.coefficient i c / 4) 1 ≤ P.referenceLog i u := by
          have single := Finset.single_le_sum (f := cut) (fun x _ => cut0 x) (Finset.mem_univ (i, c))
          have value : cut (i, c) = 1 / min (F.coefficient i c / 4) 1 := by simp only [cut, ite_eq_left positive]
          rw [value] at single
          refine single.trans (le_trans ?_ (column.value i))
          dsimp only [floor]
          linarith only [one₀, onef, abs_nonneg close]
        have result := affine_vertical_jets (ρ := 8 / P.rate band u) (f := fun j => P.referenceLog j u) (V := V) (β := β i)
          positive removed nonneg₀ hM (fun j _ => f1 j) order (column.lead i c child) cutBound (f1 i)
          (fun j h => (later j h).1) (fun j h => (later j h).2.1) near (trace.smooth i kept) (trace.jets i kept)
        have eq : EqOn (V i) (fun w => (∑ j, (F.coefficient i j : ℂ) * Complex.exp (V j w)) + β i w)
            (nodeSegment P u band) := fun w hw => trace.dependent i kept free w hw
        have rowBound : affineJetConst (F.coefficient i) c K₀ M q₀ ≤ K := by
          have single := Finset.single_le_sum (f := row) (fun x _ => row0 x) (Finset.mem_univ (i, c))
          have value : row (i, c) = affineJetConst (F.coefficient i) c K₀ M q₀ := by simp only [row, ite_eq_left positive]
          rw [value] at single
          dsimp only [K]
          linarith only [single, nonneg₀, nonnegf]
        refine ⟨fun n => (result.1 n).congr eq, ?_, ?_, ?_⟩
        · refine VJ.congr U eq (result.2.mono (polylog_mono (affineJetConst_nonneg positive hM) rowBound ?_ (f1 i)))
          dsimp only [q]; omega
        · rw [eq zero]
          have agree := P.dependent_agreement i u past free
          change (∑ j, (F.coefficient i j : ℂ) * Complex.exp (V j 0)) + β i 0 = _
          rw [trace.value i kept, agree]
          push_cast
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases lt_or_ge j c with h | h
          · rw [removed j h]; simp
          · rw [(later j h).2.2.1]
        · rw [(eq.eventuallyEq_of_mem (U.mem_nhds zero)).deriv_eq]
          have derivTerm (j : Fin m) : HasDerivAt (fun w => (F.coefficient i j : ℂ) * Complex.exp (V j w))
              ((F.coefficient i j : ℂ) * (Complex.exp (P.referenceLog j u : ℂ) * (Complex.I * (P.rate j u : ℂ)))) 0 := by
            rcases lt_or_ge j c with h | h
            · rw [removed j h]
              simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
            · obtain ⟨s, _, v, d⟩ := later j h
              have at0 : HasDerivAt (V j) (Complex.I * (P.rate j u : ℂ)) 0 := by
                rw [← d]
                exact ((s.contDiffAt U zero 1).differentiableAt (by norm_num)).hasDerivAt
              have e := (at0.cexp).const_mul (F.coefficient i j : ℂ)
              rw [v] at e
              exact e
          have βd : HasDerivAt (β i) (Complex.I * ((deriv (fun t => P.referenceBackground t i) u : ℝ) : ℂ)) 0 := by
            rw [← trace.first i kept]
            exact (((trace.smooth i kept).contDiffAt U zero 1).differentiableAt (by norm_num)).hasDerivAt
          have total := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => derivTerm j).add βd
          have realTerm (j : Fin m) : HasDerivAt (fun t => F.coefficient i j * Real.exp (P.referenceLog j t))
              (F.coefficient i j * (Real.exp (P.referenceLog j u) * P.rate j u)) u :=
            (((((P.referenceLog_smooth j).differentiable (by simp)) u).hasDerivAt).exp).const_mul _
          have realβ : HasDerivAt (fun t => P.referenceBackground t i) (deriv (fun t => P.referenceBackground t i) u) u :=
            (((contDiff_pi.mp P.referenceBackground_smooth i).differentiable (by simp)) u).hasDerivAt
          have realSum := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => realTerm j).add realβ
          have germ : P.referenceLog i =ᶠ[nhds u] fun t =>
              (∑ j, F.coefficient i j * Real.exp (P.referenceLog j t)) + P.referenceBackground t i := by
            filter_upwards [Ioi_mem_nhds past] with t ht
            exact P.dependent_agreement i t ht free
          have rate : P.rate i u = (∑ j, F.coefficient i j * (Real.exp (P.referenceLog j u) * P.rate j u)) +
              deriv (fun t => P.referenceBackground t i) u := by
            unfold FreePath.rate
            rw [germ.deriv_eq]
            exact realSum.deriv
          refine total.deriv.trans ?_
          rw [rate]
          simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp]
          rw [mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨floor₁, K₁, q₁, one₁, nonneg₁, node⟩ := nodes m
  let signed (x : Fin m × Fin m × Fin m) : ℝ := F.coefficient x.1 x.2.2 - F.coefficient x.2.1 x.2.2
  let row (x : Fin m × Fin m × Fin m) : ℝ :=
    if 0 < signed x then affineJetConst (fun l => F.coefficient x.1 l - F.coefficient x.2.1 l) x.2.2 K₁ (M + M) q₁ else 0
  let cut (x : Fin m × Fin m × Fin m) : ℝ := if 0 < signed x then 1 / min (signed x / 4) 1 else 0
  have M2 : 0 ≤ M + M := add_nonneg hM hM
  have row0 (x) : 0 ≤ row x := by
    dsimp only [row]
    split
    · exact affineJetConst_nonneg (a := fun l => F.coefficient x.1 l - F.coefficient x.2.1 l) ‹0 < signed x› M2
    · exact le_rfl
  have cut0 (x) : 0 ≤ cut x := by
    dsimp only [cut]
    split
    · have : 0 < min (signed x / 4) 1 := lt_min (by linarith [‹0 < signed x›]) one_pos
      positivity
    · exact le_rfl
  have rows0 : 0 ≤ ∑ x, row x := Finset.sum_nonneg fun x _ => row0 x
  have cuts0 : 0 ≤ ∑ x, cut x := Finset.sum_nonneg fun x _ => cut0 x
  obtain ⟨close, slow⟩ := eventually_plog_div_le (4 * (8 + 1) ^ 2 * K₁ + 1) q₁ (show (0 : ℝ) < 1 / 8 by norm_num)
  let comparable := 2 * (K₁ * (2 ^ q₁ / (1 / 6)))
  have comparable0 : 0 ≤ comparable := by positivity
  let floor := 6 + floor₁ + floorf + |close| + ∑ x, cut x
  let K := K₁ + Kf + comparable + ∑ x, row x
  let q := q₁ + qf + (q₁ + 1) * 2
  have K0 : 0 ≤ K := by positivity
  refine ⟨floor, K, q, by dsimp only [floor]; linarith only [one₁, onef, abs_nonneg close, cuts0], K0, ?_⟩
  intro P u rules column band V β trace
  have column₁ : RealColumn P u floor₁ C p :=
    column.mono (by dsimp only [floor]; linarith only [onef, abs_nonneg close, cuts0])
  have columnf : FreeColumn P u floorf C p :=
    column.free.mono (by dsimp only [floor]; linarith only [one₁, abs_nonneg close, cuts0])
  have own (i : Fin m) (kept : band ≤ i) := node P u rules column₁ band V β trace i kept (Nat.sub_le _ _)
  have six : 6 ≤ floor := by dsimp only [floor]; linarith only [one₁, onef, abs_nonneg close, cuts0]
  have f1 (j : Fin m) : 1 ≤ P.referenceLog j u := by linarith only [column.value j, six]
  have Lpos (j : Fin m) : 0 < P.rate j u := by have := column.rate j; linarith only [this, f1 j]
  have ρpos : 0 < 8 / P.rate band u := div_pos (by norm_num) (Lpos band)
  have short (j : Fin m) (h : band ≤ j) : 8 / P.rate band u ≤ 8 / P.rate j u :=
    div_le_div_of_nonneg_left (by norm_num) (Lpos j) (column.order band j h)
  have U : IsOpen (nodeSegment P u band) := isOpen_Ioo
  have adjacent (i j : Fin m) (kept : band ≤ i) (next : j.val = i.val + 1) :
      VJ 2 (K * (P.referenceLog i u - P.referenceLog j u) * plog q (P.referenceLog i u - P.referenceLog j u))
        (fun w => V i w - V j w) (nodeSegment P u band) := by
    have ij : i < j := Fin.lt_def.mpr (by omega)
    have keptj : band ≤ j := kept.trans ij.le
    set g := P.referenceLog i u - P.referenceLog j u with hg
    have g6 : 6 ≤ g := six.trans (column.gap i j ij)
    have g1 : 1 ≤ g := by linarith only [g6]
    rcases column.adjacent i j next with ⟨freeI, freeJ⟩ | ⟨iLe, jLe⟩ | ⟨depI, depJ, c, after, positive, removed, leading⟩
    · obtain ⟨l, rfl⟩ := freeI
      obtain ⟨l', rfl⟩ := freeJ
      have sub : nodeSegment P u band ⊆ nodeSegment P u (F.freeNode l) :=
        Ioo_subset_Ioo (neg_le_neg (short _ kept)) (short _ kept)
      have jets := (freeJets P u rules columnf l).2 l' next
      have eq : EqOn (fun w => V (F.freeNode l) w - V (F.freeNode l') w)
          (fun w => freeTrace P u l w - freeTrace P u l' w) (nodeSegment P u band) := fun w hw => by
        change V (F.freeNode l) w - V (F.freeNode l') w = _
        rw [trace.free l kept hw, trace.free l' keptj hw]
      refine VJ.congr U eq (VJ.mono (fun w hw => jets w (sub hw)) (polylog_mono nonnegf ?_ ?_ g1))
      · dsimp only [K]; linarith only [nonneg₁, comparable0, rows0]
      · dsimp only [q]; omega
    · obtain ⟨si, ji, _, _⟩ := own i kept
      obtain ⟨sj, jj, _, _⟩ := own j keptj
      refine (ji.sub U jj si sj).mono ?_
      have scale (x : Fin m) (le : P.referenceLog x u ≤ 6 * g) :
          K₁ * P.referenceLog x u * plog q₁ (P.referenceLog x u) ≤ K₁ * (2 ^ q₁ / (1 / 6)) * (g * plog q₁ g) := by
        have h := plog_scale (P := q₁) (show (0 : ℝ) < 1 / 6 by norm_num) (by norm_num)
          (show 1 / 6 * P.referenceLog x u ≤ g by linarith only [le]) (f1 x) (by norm_num; exact g6)
        have := mul_le_mul_of_nonneg_left h nonneg₁
        linarith only [this]
      have both := add_le_add (scale i iLe) (scale j jLe)
      refine both.trans ?_
      calc
        _ = comparable * g * plog q₁ g := by dsimp only [comparable]; ring
        _ ≤ _ := polylog_mono comparable0 (by dsimp only [K]; linarith only [nonneg₁, nonnegf, rows0])
          (by dsimp only [q]; omega) g1
    · have cAfter : band ≤ c := kept.trans after.le
      have order (l : Fin m) (h : c ≤ l) : P.referenceLog l u ≤ P.referenceLog c u := by
        rcases h.lt_or_eq with strict | same
        · linarith only [column.gap c l strict, six]
        · rw [same]
      have near (l : Fin m) (h : c ≤ l) (w : ℝ) (hw : w ∈ nodeSegment P u band) :
          (V l w).re ≤ P.referenceLog l u + 1 := by
        obtain ⟨s, jt, v, d⟩ := own l (cAfter.trans h)
        have bound := (trace_close nonneg₁ (f1 l) (column.rate l) (slow _ (le_trans (by
          dsimp only [floor]; linarith only [one₁, onef, le_abs_self close, cuts0]) (column.value l))) ρpos
          (short l (cAfter.trans h)) s jt v d w hw).1
        linarith only [(abs_le.mp bound).2]
      have cutBound : 1 / min ((F.coefficient i c - F.coefficient j c) / 4) 1 ≤ g := by
        have single := Finset.single_le_sum (f := cut) (fun x _ => cut0 x) (Finset.mem_univ (i, j, c))
        have value : cut (i, j, c) = 1 / min ((F.coefficient i c - F.coefficient j c) / 4) 1 := by
          simp only [cut, signed, ite_eq_left positive]
        rw [value] at single
        refine single.trans (le_trans ?_ (column.gap i j ij))
        dsimp only [floor]
        linarith only [one₁, onef, abs_nonneg close]
      have result := affine_vertical_jets (a := fun l => F.coefficient i l - F.coefficient j l) (c := c)
        (ρ := 8 / P.rate band u) (f := fun l => P.referenceLog l u) (V := V) (β := fun w => β i w - β j w)
        positive removed nonneg₁ M2 (fun l _ => f1 l) order leading cutBound g1
        (fun l h => (own l (cAfter.trans h)).1) (fun l h => (own l (cAfter.trans h)).2.1) near
        ((trace.smooth i kept).sub (trace.smooth j keptj))
        ((trace.jets i kept).sub U (trace.jets j keptj) (trace.smooth i kept) (trace.smooth j keptj))
      have eq : EqOn (fun w => V i w - V j w) (fun w => (∑ l, ((F.coefficient i l - F.coefficient j l : ℝ) : ℂ) *
          Complex.exp (V l w)) + (β i w - β j w)) (nodeSegment P u band) := fun w hw => by
        change V i w - V j w = _
        rw [trace.dependent i kept depI w hw, trace.dependent j keptj depJ w hw]
        simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
        ring
      have rowBound : affineJetConst (fun l => F.coefficient i l - F.coefficient j l) c K₁ (M + M) q₁ ≤ K := by
        have single := Finset.single_le_sum (f := row) (fun x _ => row0 x) (Finset.mem_univ (i, j, c))
        have value : row (i, j, c) = affineJetConst (fun l => F.coefficient i l - F.coefficient j l) c K₁ (M + M) q₁ := by
          simp only [row, signed, ite_eq_left positive]
        rw [value] at single
        dsimp only [K]
        linarith only [single, nonneg₁, nonnegf, comparable0]
      refine VJ.congr U eq (result.2.mono (polylog_mono (affineJetConst_nonneg positive M2) rowBound ?_ g1))
      dsimp only [q]; omega
  have allGaps : ∀ (step : ℕ) (i j : Fin m), band ≤ i → j.val = i.val + 1 + step →
      VJ 2 (K * (P.referenceLog i u - P.referenceLog j u) * plog q (P.referenceLog i u - P.referenceLog j u))
        (fun w => V i w - V j w) (nodeSegment P u band) := by
    intro step
    induction step with
    | zero => exact fun i j kept next => adjacent i j kept (by omega)
    | succ step ih =>
      intro i j kept far
      let e : Fin m := ⟨i.val + 1, by have := j.isLt; omega⟩
      have ie : i < e := Fin.lt_def.mpr (by dsimp only [e]; omega)
      have ej : e < j := Fin.lt_def.mpr (by dsimp only [e]; omega)
      have first := adjacent i e kept rfl
      have rest := ih e j (kept.trans ie.le) (by dsimp only [e]; omega)
      have si := (own i kept).1
      have se := (own e (kept.trans ie.le)).1
      have sj := (own j (kept.trans (ie.trans ej).le)).1
      have sum := first.add U rest (si.sub se) (se.sub sj)
      rw [show (fun w => V i w - V j w) = fun w => (V i w - V e w) + (V e w - V j w) from funext fun w => by ring]
      refine sum.mono ?_
      set g₁ := P.referenceLog i u - P.referenceLog e u
      set g₂ := P.referenceLog e u - P.referenceLog j u
      have h₁ : 1 ≤ g₁ := by linarith only [column.gap i e ie, six]
      have h₂ : 1 ≤ g₂ := by linarith only [column.gap e j ej, six]
      have total : P.referenceLog i u - P.referenceLog j u = g₁ + g₂ := by simp only [g₁, g₂]; ring
      rw [total]
      have a := mul_le_mul_of_nonneg_left (plog_mono h₁ (show g₁ ≤ g₁ + g₂ by linarith only [h₂]) q)
        (mul_nonneg K0 (by linarith only [h₁]) : 0 ≤ K * g₁)
      have b := mul_le_mul_of_nonneg_left (plog_mono h₂ (show g₂ ≤ g₁ + g₂ by linarith only [h₁]) q)
        (mul_nonneg K0 (by linarith only [h₂]) : 0 ≤ K * g₂)
      linarith only [a, b]
  intro i kept
  obtain ⟨s, j, v, d⟩ := own i kept
  refine ⟨s, j.mono (polylog_mono nonneg₁ ?_ ?_ (f1 i)), v, d, fun j' h => ?_⟩
  · dsimp only [K]; linarith only [nonnegf, comparable0, rows0]
  · dsimp only [q]; omega
  · have lt := Fin.lt_def.mp h
    exact allGaps (j'.val - i.val - 1) i j' kept (by omega)

#print axioms affine_vertical_jets
#print axioms bandTrace_jets

end Hilbert16.CleanRoom
