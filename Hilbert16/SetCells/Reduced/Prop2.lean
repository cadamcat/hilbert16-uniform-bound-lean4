import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Pending.FinitenessUnits
import Hilbert16.SetCells.Pending.GeneralCombination
import Hilbert16.SetCells.Pending.GeneralNhds
import Hilbert16.SetCells.Pending.WeierstrassMonic
import Hilbert16.SetCells.Reduced.AnalyticDefs
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Localize
import Hilbert16.SetCells.Reduced.Prop2Defs
import Hilbert16.SetCells.Reduced.Prop2Monic
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.ReducedOnNN
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
import Hilbert16.SetCells.Reduced.WritingTools
/-!
# Proposition 2 of Lion–Rolin

Analytic functions of bounded reduced base functions and the last
coordinate are reduced, with nonnegative exponents of the distance. The
proof goes through the finiteness theorem of Hörmander (an analytic
function near a point is a combination of coefficient functions with unit
multipliers), which reduces to functions that are general in the last
variable of bounded order everywhere; those are handled by induction on the
order, using Weierstrass preparation to get a monic polynomial, the
Tschirnhaus transform, and regions comparing the size of the last variable
with the coefficient scales.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- The order-zero claim C_0: a nonvanishing analytic function composed with
the evaluation map is reduced, with no distance powers: localize to pieces of
constant sign, and write it on each side of `y = 0` and on `y = 0`.
Source: refs/lion-rolin-1997-aif-1583.txt:628–630 (C_0 triviale). -/
theorem prop2_unit (hB : ReducedAlgebra (R n))
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    (hbdd : Bornology.IsBounded (prop2Args φ '' C))
    {F : Space (N + 1) → ℝ} {O : Set (Space (N + 1))} (hO : IsOpen O)
    (hF : AnalyticOnNhd ℝ F O)
    (hcl : closure (prop2Args φ '' C) ⊆ O)
    (hne : ∀ w ∈ closure (prop2Args φ '' C), F w ≠ 0) :
    ReducedOnNN C (fun z => F (prop2Args φ z)) := by
  classical
  have hFc : ContinuousOn F O := hF.continuousOn
  let U : Bool → Set (Space (N + 1)) := fun b => O ∩ F ⁻¹' (if b then Ioi 0 else Iio 0)
  have hU (b : Bool) : IsOpen (U b) := by
    cases b
    · exact hFc.isOpen_inter_preimage hO isOpen_Iio
    · exact hFc.isOpen_inter_preimage hO isOpen_Ioi
  have hcov : closure (prop2Args φ '' C) ⊆ ⋃ b, U b := by
    intro w hw
    rcases lt_or_gt_of_ne (hne w hw) with h | h
    · exact mem_iUnion.mpr ⟨false, hcl hw, by simpa using h⟩
    · exact mem_iUnion.mpr ⟨true, hcl hw, by simpa using h⟩
  obtain ⟨k, T, hT, hTC, hTcov, hTU⟩ :=
    localize (prop2Args φ) (rset_prop2_box hB hC hφ) hbdd U hU hcov
  refine ReducedOnNN.of_cover T (fun z hz => hTcov z hz) (fun l => ?_)
  obtain ⟨b, hb⟩ := hTU l
  set ε : ℝ := if b then 1 else -1 with hεdef
  have hεε : ε * ε = 1 := by cases b <;> simp [hεdef]
  have hεF : ∀ w ∈ U b, 0 < ε * F w := by
    intro w hw
    cases b
    · have : F w < 0 := by simpa using hw.2
      simp only [hεdef, Bool.false_eq_true, ite_false]; linarith
    · have : 0 < F w := by simpa using hw.2
      simp only [hεdef, ite_true]; linarith
  have hbddT : Bornology.IsBounded (prop2Args φ '' T l) :=
    hbdd.subset (image_mono (hTC l))
  have hUo : IsOpen (U b) := hU b
  have hFU : AnalyticOnNhd ℝ F (U b) := fun w hw => hF w hw.1
  -- three pieces: `y > 0`, `y < 0`, `y = 0`
  have hpos : RSet (R (n + 1)) {z : Space (n + 1) | 0 < z (Fin.last n)} :=
    (rset_succ_lt_last hB (hB.const 0)).congr (by ext; simp)
  have hneg : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) < 0} :=
    (rset_succ_last_lt hB (hB.const 0)).congr (by ext; simp)
  have hzero : RSet (R (n + 1)) {z : Space (n + 1) | z (Fin.last n) = 0} :=
    (rset_succ_last_eq hB (hB.const 0)).congr (by ext; simp)
  refine ReducedOnNN.of_cover ![T l ∩ {z | 0 < z (Fin.last n)}, T l ∩ {z | z (Fin.last n) < 0},
    T l ∩ {z | z (Fin.last n) = 0}] (fun z hz => ?_) (fun i => ?_)
  · rcases lt_trichotomy (z (Fin.last n)) 0 with h | h | h
    · exact ⟨1, hz, h⟩
    · exact ⟨2, hz, h⟩
    · exact ⟨0, hz, h⟩
  have hcl' (S : Set (Space (n + 1))) (hS : S ⊆ T l) : closure (prop2Args φ '' S) ⊆ U b :=
    (closure_mono (image_mono hS)).trans hb
  let c₁ : Fin (N + 1) → Space n → ℝ := Fin.snoc (α := fun _ => Space n → ℝ) φ (fun _ => 1)
  let q₁ : Fin (N + 1) → ℚ := Fin.snoc (α := fun _ => ℚ) (fun _ => 0) 1
  have hc₁ : ∀ j, R n (c₁ j) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [c₁] using hB.const 1
    · simpa [c₁] using hφ i
  have hargs₁ (z : Space (n + 1)) :
      monoArgs (fun _ => 0) c₁ q₁ z = Fin.snoc (fun i => φ i (Fin.init z)) |z (Fin.last n)| := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [monoArgs, c₁, q₁, dist₁]
    · simp [monoArgs, c₁, q₁, dist₁]
  fin_cases i
  · -- `y > 0`
    have hS : RSet (R (n + 1)) (T l ∩ {z | 0 < z (Fin.last n)}) := (hT l).inter hpos
    refine ReducedOnNN.of_writing hS (Writing.ofFactor (hB.const 0) (hB.const ε) 0 hc₁ q₁
      (prop2Args φ) (hbddT.subset (image_mono inter_subset_left)) id continuous_id
      (fun z hz => ?_) (V := fun v => ε * F v) hUo (fun w hw => analyticAt_const.mul (hFU w hw))
      hεF
      (fun w hw => hcl' _ inter_subset_left hw) (Or.inl fun z hz => ?_) (fun z hz => ?_)) le_rfl
    · rw [hargs₁, abs_of_pos hz.2]; rfl
    · exact hz.2.ne'
    · simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
      rw [hargs₁, abs_of_pos hz.2, ← mul_assoc, hεε, one_mul]; rfl
  · -- `y < 0`
    have hS : RSet (R (n + 1)) (T l ∩ {z | z (Fin.last n) < 0}) := (hT l).inter hneg
    refine ReducedOnNN.of_writing hS (Writing.ofFactor (hB.const 0) (hB.const ε) 0 hc₁ q₁
      (prop2Args φ) (hbddT.subset (image_mono inter_subset_left)) reflectLast continuous_reflectLast
      (fun z hz => ?_) (V := fun v => ε * F (reflectLast v)) (hUo.preimage continuous_reflectLast)
      (fun w hw => analyticAt_const.mul (AnalyticAt.comp (g := F) (f := reflectLast)
        (hFU _ hw) (analyticAt_reflectLast w)))
      (fun w hw => hεF _ hw)
      (fun w hw => by
        show reflectLast (reflectLast w) ∈ U b
        rw [reflectLast_reflectLast]; exact hcl' _ inter_subset_left hw)
      (Or.inl fun z hz => ?_) (fun z hz => ?_)) le_rfl
    · rw [hargs₁, abs_of_neg hz.2]
      simp [reflectLast, prop2Args]
    · simpa using hz.2.ne
    · simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
      rw [hargs₁, abs_of_neg hz.2, ← mul_assoc, hεε, one_mul]
      congr 1
      simp [reflectLast, prop2Args]
  · -- `y = 0`
    have hS : RSet (R (n + 1)) (T l ∩ {z | z (Fin.last n) = 0}) := (hT l).inter hzero
    have hclosed : IsClosed {w : Space (N + 1) | w (Fin.last N) = 0} :=
      isClosed_eq (continuous_apply _) continuous_const
    refine ReducedOnNN.of_writing hS (Writing.ofFactor (hB.const 0) (hB.const ε) 0 hφ
      (fun _ => 0) (prop2Args φ) (hbddT.subset (image_mono inter_subset_left)) Fin.init
      (continuous_pi fun i => continuous_apply _) (fun z hz => ?_)
      (V := fun v => ε * F (Fin.snoc v 0)) (hUo.preimage continuous_snoc_zero)
      (fun w hw => analyticAt_const.mul (AnalyticAt.comp (g := F)
        (f := fun v : Space N => (Fin.snoc v 0 : Space (N + 1))) (hFU _ hw) (analyticAt_snoc_zero w)))
      (fun w hw => hεF _ hw) (fun w hw => ?_) (Or.inr ⟨rfl, fun _ => rfl⟩) (fun z hz => ?_)) le_rfl
    · funext i
      simp [monoArgs, prop2Args, Fin.init]
    · have hw0 : w (Fin.last N) = 0 := by
        refine closure_minimal ?_ hclosed hw
        rintro _ ⟨z, hz, rfl⟩
        have h0 : z (Fin.last n) = 0 := hz.2
        simp [prop2Args, h0]
      show (Fin.snoc (Fin.init w) 0 : Space (N + 1)) ∈ U b
      rw [← hw0, Fin.snoc_init_self]
      exact hcl' _ inter_subset_left hw
    · simp only [Rat.cast_zero, Real.rpow_zero, mul_one, Function.comp]
      rw [← mul_assoc, hεε, one_mul]
      congr 1
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have h0 : z (Fin.last n) = 0 := hz.2
        simp [prop2Args, monoArgs, h0]
      · simp [prop2Args, monoArgs]

/-- Claim C_{d+1} from claim C_d: near points of order at most `d` use the
claim, near points of order `d + 1` use Weierstrass preparation and
`prop2_monic`; compactness and localization combine the pieces.
Source: refs/lion-rolin-1997-aif-1583.txt:630–640 (§1.5, d'après la propriété 3 et le
théorème de préparation). -/
theorem prop2_step (hA : AClaim n) (hB : ReducedAlgebra (R n)) {d : ℕ}
    (IH : Prop2Claim n d) : Prop2Claim n (d + 1) := by
  classical
  intro N' C hC φ hφ hbdd F O hO hF hcl hgen
  set K := closure (prop2Args φ '' C) with hK
  -- a neighborhood of each point of the compact image on which the claim holds
  have hloc : ∀ w : K, ∃ W : Set (Space (N' + 1)), IsOpen W ∧ (w : Space (N' + 1)) ∈ W ∧
      ∀ T : Set (Space (n + 1)), RSet (R (n + 1)) T → T ⊆ C →
        closure (prop2Args φ '' T) ⊆ W → ReducedOnNN T (fun z => F (prop2Args φ z)) := by
    rintro ⟨w, hw⟩
    by_cases hd : yGeneralLE F w d
    · obtain ⟨W₀, hW₀, hwW₀, hgW₀⟩ := yGeneralLE_nhds (hF w (hcl hw)) hd
      refine ⟨W₀ ∩ O, hW₀.inter hO, ⟨hwW₀, hcl hw⟩, fun T hT hTC hTW => ?_⟩
      exact IH N' hT hφ (hbdd.subset (image_mono hTC)) (hW₀.inter hO)
        (fun v hv => hF v hv.2) hTW (fun v hv => hgW₀ v (hTW hv).1)
    · have hle := hgen w hw
      have hord : analyticOrderAt (fun t : ℝ => F (Fin.snoc (Fin.init w)
          (w (Fin.last N') + t))) 0 = ((d + 1 : ℕ) : ℕ∞) := by
        unfold yGeneralLE at hd hle
        refine le_antisymm hle ?_
        have hlt := lt_of_not_ge hd
        have := (ENat.add_one_le_iff (ENat.coe_ne_top d)).mpr hlt
        exact_mod_cast this
      obtain ⟨A', I, a, u, hwA, hwI, hA'o, hIo, hsubO, ha, hu, hu0, heq⟩ :=
        wpt_monic_at hF hO (hcl hw) hord
      refine ⟨snocBox '' (A' ×ˢ I), isOpen_snocBox hA'o hIo,
        by rw [snocBox_image]; exact ⟨hwA, hwI⟩, fun T hT hTC hTW => ?_⟩
      have h := prop2_monic hA hB IH hT hφ (hbdd.subset (image_mono hTC)) hA'o hIo hTW
        (t₀ := w (Fin.last N')) ha hu hu0
      refine h.congr hT (fun z hz => ?_)
      have hmem : prop2Args φ z ∈ snocBox '' (A' ×ˢ I) := hTW (subset_closure
        (mem_image_of_mem _ hz))
      rw [snocBox_image] at hmem
      have := heq _ hmem.1 _ hmem.2
      rw [Fin.snoc_init_self] at this
      rw [this]
      simp only [prop2Args, Fin.init_snoc, Fin.snoc_last]
  choose W hWo hwW hWred using hloc
  have hcov : K ⊆ ⋃ w : K, W w := fun v hv => mem_iUnion.mpr ⟨⟨v, hv⟩, hwW ⟨v, hv⟩⟩
  obtain ⟨k, T, hT, hTC, hTcov, hTU⟩ :=
    localize (prop2Args φ) (rset_prop2_box hB hC hφ) hbdd W hWo hcov
  refine ReducedOnNN.of_cover T hTcov (fun l => ?_)
  obtain ⟨i, hi⟩ := hTU l
  exact hWred i (T l) (hT l) (hTC l) hi

/-- The claims for all orders, by induction from the unit case.
Source: refs/lion-rolin-1997-aif-1583.txt:628–630. -/
theorem prop2_claim_all (hA : AClaim n) (hB : ReducedAlgebra (R n)) (d : ℕ) :
    Prop2Claim n d := by
  induction d with
  | zero =>
      intro N' C hC φ hφ _hbdd F O hO hF hcl hgen
      apply prop2_unit hB hC hφ _hbdd hO hF hcl
      intro w hw
      have hline : AnalyticAt ℝ (fun t : ℝ => Fin.snoc (Fin.init w) (w (Fin.last N') + t)) 0 := by
        apply AnalyticAt.pi
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_last]
          exact analyticAt_const.add analyticAt_id
        · simp only [Fin.snoc_castSucc]
          exact analyticAt_const
      have h0eq : (fun t : ℝ => Fin.snoc (Fin.init w) (w (Fin.last N') + t)) 0 = w := by
        show Fin.snoc (Fin.init w) (w (Fin.last N') + 0) = w
        rw [add_zero, Fin.snoc_init_self]
      have hFw : AnalyticAt ℝ F
          ((fun t : ℝ => Fin.snoc (Fin.init w) (w (Fin.last N') + t)) 0) := by
        rw [h0eq]
        exact hF w (hcl hw)
      have hanF : AnalyticAt ℝ (fun t : ℝ => F (Fin.snoc (Fin.init w) (w (Fin.last N') + t))) 0 :=
        AnalyticAt.comp
          (f := (fun t : ℝ => Fin.snoc (Fin.init w) (w (Fin.last N') + t))) (x := 0)
          hFw hline
      have h0 : analyticOrderAt (fun t : ℝ => F (Fin.snoc (Fin.init w) (w (Fin.last N') + t))) 0
          ≤ (0 : ℕ∞) := by
        simpa [yGeneralLE] using hgen w hw
      have h0z := le_antisymm h0 zero_le
      rcases (analyticOrderAt_eq_zero.mp h0z) with h | h
      · exact absurd hanF h
      · have hwt : F (Fin.snoc (Fin.init w) (w (Fin.last N') + 0)) = F w := by
          rw [add_zero, Fin.snoc_init_self]
        rw [hwt] at h
        exact h
  | succ d ih => exact prop2_step hA hB (ih)

/-- Proposition 2 from finiteness data on a product neighborhood: the
[DD]-reduction. Where all coefficients `G_i = F_i ∘ φ` vanish the function is
zero; where `G_k` dominates, it is `G_k` times a combination with bounded
coefficients `G_i / G_k`, one of them equal to one, which is general of order
at most `d` (claim C_d).
Source: refs/lion-rolin-1997-aif-1583.txt:636–668 (réduction de [DD]). -/
theorem prop2_of_finite_data (hA : AClaim n) (hB : ReducedAlgebra (R n)) {d : ℕ}
    (hclaim : Prop2Claim n d)
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    (hbdd : Bornology.IsBounded (prop2Args φ '' C))
    {A' : Set (Space N)} {I : Set ℝ} (hA'o : IsOpen A') (hIo : IsOpen I)
    (hsub : closure (prop2Args φ '' C) ⊆ snocBox '' (A' ×ˢ I))
    {FF : Fin (d + 1) → Space N → ℝ} {UU : Fin (d + 1) → Space (N + 1) → ℝ} {t₀ : ℝ}
    (hFF : ∀ i, AnalyticOnNhd ℝ (FF i) A')
    (hUU : ∀ i, AnalyticOnNhd ℝ (UU i) (snocBox '' (A' ×ˢ I)))
    (hgen : ∀ w ∈ snocBox '' (A' ×ˢ I), ∀ c : Fin (d + 1) → ℝ, c ≠ 0 →
      yGeneralLE (fun v => ∑ i, c i * (v (Fin.last N) - t₀) ^ (i : ℕ) * UU i v) w d) :
    ReducedOnNN C (fun z => ∑ i, FF i (fun j => φ j (Fin.init z)) *
      (z (Fin.last n) - t₀) ^ (i : ℕ) * UU i (prop2Args φ z)) := by
  classical
  have hGex (i : Fin (d + 1)) := exists_R_comp_on hA hB hC hφ hbdd hA'o (hFF i)
    (fun w hw => by have := hsub hw; rw [snocBox_image] at this; exact this.1)
  choose G hG hGeq using hGex
  have hfC : ∀ z ∈ C, (∑ i, FF i (fun j => φ j (Fin.init z)) *
      (z (Fin.last n) - t₀) ^ (i : ℕ) * UU i (prop2Args φ z)) =
      ∑ i, G i (Fin.init z) * (z (Fin.last n) - t₀) ^ (i : ℕ) * UU i (prop2Args φ z) := by
    intro z hz
    simp only [hGeq _ z hz]
  let Binf : Set (Space n) := {x | ∀ i, G i x = 0}
  let Bk : Fin (d + 1) → Set (Space n) := fun k => {x | G k x ≠ 0 ∧ ∀ i, |G i x| ≤ |G k x|}
  have hBinf : RSet (R n) Binf :=
    (RSet.iInter fun i => RSet.zero (hG i)).congr (by ext x; simp [Binf])
  have hBk (k : Fin (d + 1)) : RSet (R n) (Bk k) :=
    ((RSet.zero (hG k)).compl.inter (RSet.iInter fun i =>
      RSet.le hB (hB.abs (hG i)) (hB.abs (hG k)))).congr (by ext x; simp [Bk])
  refine ReducedOnNN.of_cover (Fin.cons (C ∩ {z | Fin.init z ∈ Binf})
    (fun k => C ∩ {z | Fin.init z ∈ Bk k})) (fun z hz => ?_) (fun i => ?_)
  · by_cases h0 : ∀ i, G i (Fin.init z) = 0
    · exact ⟨0, by simpa using ⟨hz, h0⟩⟩
    · push_neg at h0
      obtain ⟨j, hj⟩ := h0
      obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
        (fun i => |G i (Fin.init z)|) Finset.univ_nonempty
      have hkne : G k (Fin.init z) ≠ 0 := by
        intro h
        have := hk j (Finset.mem_univ j)
        rw [h, abs_zero] at this
        exact hj (abs_nonpos_iff.mp this)
      exact ⟨k.succ, by simpa using ⟨hz, hkne, fun i => hk i (Finset.mem_univ i)⟩⟩
  refine Fin.cases ?_ (fun k => ?_) i
  · -- all coefficients vanish: the function is zero
    simp only [Fin.cons_zero]
    refine ReducedOnNN.of_writing (hC.inter (rset_succ_base hB hBinf))
      ((Writing.ofBase hB _ (hB.const 0)).congr (fun z hz => ?_)) le_rfl
    rw [hfC z hz.1]
    have h0 : ∀ i, G i (Fin.init z) = 0 := hz.2
    simp [h0]
  · simp only [Fin.cons_succ]
    set T := C ∩ {z | Fin.init z ∈ Bk k} with hTdef
    have hT : RSet (R (n + 1)) T := hC.inter (rset_succ_base hB (hBk k))
    obtain ⟨Gk, hGk, hGk0, hGkeq⟩ := hB.exists_ne_modify (hG k)
    let lam : Fin (d + 1) → Space n → ℝ := fun i x => G i x * (Gk x)⁻¹
    have hlam (i : Fin (d + 1)) : R n (lam i) := hB.mul _ _ (hG i) (hB.inv _ hGk hGk0)
    let φ₂ : Fin ((d + 1) + N) → Space n → ℝ := Fin.append lam φ
    have hφ₂ (j : Fin ((d + 1) + N)) : R n (φ₂ j) := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa [φ₂] using hlam i
      · simpa [φ₂] using hφ i
    let σ : Fin (N + 1) → Fin ((d + 1) + N + 1) :=
      Fin.snoc (α := fun _ => Fin ((d + 1) + N + 1)) (fun j => (Fin.natAdd (d + 1) j).castSucc)
        (Fin.last _)
    let P : Space ((d + 1) + N + 1) → Space (N + 1) := fun v j => v (σ j)
    have hPclm : P = ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin ((d + 1) + N + 1) => ℝ) (σ j)) := by
      funext v j; rfl
    have hPc : Continuous P := by rw [hPclm]; exact ContinuousLinearMap.continuous _
    have hPa (v) : AnalyticAt ℝ P v := by rw [hPclm]; exact ContinuousLinearMap.analyticAt _ _
    have hP2 (z : Space (n + 1)) : P (prop2Args φ₂ z) = prop2Args φ z := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [P, σ, prop2Args, Fin.snoc_last]
      · simp only [P, σ, prop2Args, Fin.snoc_castSucc, φ₂, Fin.append_right]
    have hlamv (z : Space (n + 1)) (i : Fin (d + 1)) :
        prop2Args φ₂ z (Fin.castSucc (Fin.castAdd N i)) = lam i (Fin.init z) := by
      simp [prop2Args, φ₂]
    let H : Space ((d + 1) + N + 1) → ℝ := fun v => ∑ i, v (Fin.castSucc (Fin.castAdd N i)) *
      (v (Fin.last _) - t₀) ^ (i : ℕ) * UU i (P v)
    let OH : Set (Space ((d + 1) + N + 1)) := P ⁻¹' (snocBox '' (A' ×ˢ I))
    have hOH : IsOpen OH := (isOpen_snocBox hA'o hIo).preimage hPc
    have hH : AnalyticOnNhd ℝ H OH := by
      intro v hv
      refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
      refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((d + 1) + N + 1) => ℝ)
        _).analyticAt v |>.mul ((((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin ((d + 1) + N + 1) => ℝ) _).analyticAt v).sub analyticAt_const).pow _))
        |>.mul ?_
      exact AnalyticAt.comp (g := UU i) (f := P) (hUU i _ hv) (hPa v)
    -- bounds
    obtain ⟨K₀, hK₀⟩ := coord_bound hbdd
    have hlam1 : ∀ z ∈ T, ∀ i, |lam i (Fin.init z)| ≤ 1 := by
      intro z hz i
      have hk : G k (Fin.init z) ≠ 0 := hz.2.1
      have hle : |G i (Fin.init z)| ≤ |G k (Fin.init z)| := hz.2.2 i
      simp only [lam, hGkeq _ hk, abs_mul, abs_inv]
      rw [mul_inv_le_iff₀ (abs_pos.mpr hk), one_mul]
      exact hle
    have hbdd₂ : Bornology.IsBounded (prop2Args φ₂ '' T) := by
      refine isBounded_of_coord (max K₀ 1) ?_
      rintro _ ⟨z, hz, rfl⟩ j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · have := hK₀ _ (mem_image_of_mem _ hz.1) (Fin.last N)
        simp only [prop2Args, Fin.snoc_last] at this ⊢
        exact le_trans this (le_max_left _ _)
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [hlamv]; exact le_trans (hlam1 z hz i) (le_max_right _ _)
        · have := hK₀ _ (mem_image_of_mem _ hz.1) (Fin.castSucc i)
          simp only [prop2Args, Fin.snoc_castSucc, φ₂, Fin.append_right] at this ⊢
          exact le_trans this (le_max_left _ _)
    have hPimg : P '' (prop2Args φ₂ '' T) ⊆ prop2Args φ '' C := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hP2]
      exact mem_image_of_mem _ hz.1
    have hPcl : ∀ v ∈ closure (prop2Args φ₂ '' T), P v ∈ snocBox '' (A' ×ˢ I) :=
      fun v hv => hsub (closure_mono hPimg (map_mem_closure hPc hv (fun w hw => mem_image_of_mem P hw)))
    have hclH : closure (prop2Args φ₂ '' T) ⊆ OH := fun v hv => hPcl v hv
    have hgenH : ∀ v ∈ closure (prop2Args φ₂ '' T), yGeneralLE H v d := by
      intro v hv
      let c : Fin (d + 1) → ℝ := fun i => v (Fin.castSucc (Fin.castAdd N i))
      have hck : c k = 1 := by
        have hcont : Continuous (fun w : Space ((d + 1) + N + 1) =>
            w (Fin.castSucc (Fin.castAdd N k))) := continuous_apply _
        have hclosed : IsClosed {w : Space ((d + 1) + N + 1) |
            w (Fin.castSucc (Fin.castAdd N k)) = 1} := isClosed_eq hcont continuous_const
        refine closure_minimal ?_ hclosed hv
        rintro _ ⟨z, hz, rfl⟩
        show prop2Args φ₂ z (Fin.castSucc (Fin.castAdd N k)) = 1
        rw [hlamv]
        have hk : G k (Fin.init z) ≠ 0 := hz.2.1
        simp only [lam, hGkeq _ hk]
        exact mul_inv_cancel₀ hk
      have hc : c ≠ 0 := fun h => by
        have := congrFun h k
        rw [hck] at this
        exact one_ne_zero this
      have hg := hgen (P v) (hPcl v hv) c hc
      unfold yGeneralLE at hg ⊢
      convert hg using 2
      funext t
      simp only [H, c]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hPs : P (Fin.snoc (Fin.init v) (v (Fin.last _) + t)) =
          Fin.snoc (Fin.init (P v)) (P v (Fin.last N) + t) := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [P, σ, Fin.snoc_last]
        · simp only [P, σ, Fin.snoc_castSucc, Fin.init]
      rw [hPs]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.init, P, σ]
    have h1 := hclaim ((d + 1) + N) hT hφ₂ hbdd₂ hOH hH hclH hgenH
    have h2 := h1.mul_base hB hGk
    refine h2.congr hT (fun z hz => ?_)
    rw [hfC z hz.1]
    simp only [H, hP2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hlamv]
    have hk : G k (Fin.init z) ≠ 0 := hz.2.1
    simp only [prop2Args, Fin.snoc_last, lam]
    rw [hGkeq _ hk]
    field_simp

/-- Proposition 2: analytic functions of bounded reduced base functions and
the last coordinate are reduced, with nonnegative distance exponents.
Compactness gives finitely many product neighborhoods with finiteness data
on which every nonzero combination is general of bounded order; on each
localized piece the data reduction applies.
Source: refs/lion-rolin-1997-aif-1583.txt:520–560 (§1.4, énoncé et réductions),
refs/lion-rolin-1997-aif-1583.txt:630–700 (§1.5, preuve). -/
theorem prop2_reduced (hA : AClaim n) (hB : ReducedAlgebra (R n))
    {C : Set (Space (n + 1))} (hC : RSet (R (n + 1)) C)
    {N : ℕ} {φ : Fin N → Space n → ℝ} (hφ : ∀ i, R n (φ i))
    (hbdd : Bornology.IsBounded (prop2Args φ '' C))
    {F : Space (N + 1) → ℝ} {O : Set (Space (N + 1))} (hO : IsOpen O)
    (hF : AnalyticOnNhd ℝ F O) (hcl : closure (prop2Args φ '' C) ⊆ O) :
    ReducedOnNN C (fun z => F (prop2Args φ z)) := by
  classical
  set K := closure (prop2Args φ '' C) with hK
  have hloc : ∀ w : K, ∃ W : Set (Space (N + 1)), IsOpen W ∧ (w : Space (N + 1)) ∈ W ∧
      ∀ T : Set (Space (n + 1)), RSet (R (n + 1)) T → T ⊆ C →
        closure (prop2Args φ '' T) ⊆ W → ReducedOnNN T (fun z => F (prop2Args φ z)) := by
    rintro ⟨w, hw⟩
    obtain ⟨d, A', I, hwA, hwI, hA'o, hIo, hsubO, FF, UU, hFF, hUU, hUU0, heq⟩ :=
      finiteness_units_at hF hO (hcl hw)
    have hwbox : w ∈ snocBox '' (A' ×ˢ I) := by rw [snocBox_image]; exact ⟨hwA, hwI⟩
    obtain ⟨B', J, hwB, hwJ, hB'o, hJo, hgen⟩ := combo_general (d := d)
      (fun i => hUU i w hwbox) (fun i => hUU0 i w hwbox)
    have hsmall : snocBox '' ((A' ∩ B') ×ˢ (I ∩ J)) ⊆ snocBox '' (A' ×ˢ I) := by
      rw [snocBox_image, snocBox_image]
      exact fun v hv => ⟨hv.1.1, hv.2.1⟩
    refine ⟨snocBox '' ((A' ∩ B') ×ˢ (I ∩ J)), isOpen_snocBox (hA'o.inter hB'o) (hIo.inter hJo),
      by rw [snocBox_image]; exact ⟨⟨hwA, hwB⟩, hwI, hwJ⟩, fun T hT hTC hTW => ?_⟩
    have h := prop2_of_finite_data hA hB (prop2_claim_all hA hB d) hT hφ
      (hbdd.subset (image_mono hTC)) (hA'o.inter hB'o) (hIo.inter hJo) hTW
      (FF := FF) (UU := UU) (t₀ := w (Fin.last N))
      (fun i v hv => hFF i v hv.1) (fun i v hv => hUU i v (hsmall hv))
      (fun v hv c hc => by
        rw [snocBox_image] at hv
        have := hgen _ hv.1.2 _ hv.2.2 c hc
        rwa [Fin.snoc_init_self] at this)
    refine h.congr hT (fun z hz => ?_)
    have hmem : prop2Args φ z ∈ snocBox '' (A' ×ˢ I) :=
      hsmall (hTW (subset_closure (mem_image_of_mem _ hz)))
    rw [snocBox_image] at hmem
    have := heq _ hmem.1 _ hmem.2
    rw [Fin.snoc_init_self] at this
    rw [this]
    simp only [prop2Args, Fin.init_snoc, Fin.snoc_last]
  choose W hWo hwW hWred using hloc
  have hcov : K ⊆ ⋃ w : K, W w := fun v hv => mem_iUnion.mpr ⟨⟨v, hv⟩, hwW ⟨v, hv⟩⟩
  obtain ⟨k, T, hT, hTC, hTcov, hTU⟩ :=
    localize (prop2Args φ) (rset_prop2_box hB hC hφ) hbdd W hWo hcov
  refine ReducedOnNN.of_cover T hTcov (fun l => ?_)
  obtain ⟨i, hi⟩ := hTU l
  exact hWred i (T l) (hT l) (hTC l) hi

end Hilbert16.SetCells.Reduced
