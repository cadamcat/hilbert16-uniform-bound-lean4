import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditivePrimitives.JetLeibniz
import Hilbert16.AdditivePrimitives.RadialEstimates
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.FormalRadialWordJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordDerivative
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteWordJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialWordPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Splitting the residual of the differentiated triangular equation -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology BigOperators

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

private theorem finite_residual_sum_identity {α β : Type*} (s : Finset α) (b : Finset β)
    (T U : α → ℂ) (P G : β → α → ℂ) :
    (∑ x ∈ s, T x * U x) - (∑ y ∈ b, ∑ x ∈ s, P y x * G y x) =
      (∑ x ∈ s, T x * (U x - ∑ y ∈ b, G y x)) +
        ∑ y ∈ b, ∑ x ∈ s, (T x - P y x) * G y x := by
  classical
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  ring

/- Proof sketch. Put `y = zeroPositiveArguments S z` and `R = t`; `y ∈ C.box t`
(`zeroPos_mem_box`), an open set (`isOpen_coefBox`) on which `formalTerm` and
`radialSlowPartial` are analytic (`analyticOnNhd_formalTerm`, `RadialSlow.lean:263`;
`analyticOnNhd_radialSlowPartial`, `RadialEstimates.lean:362`; `q > threshold > 1 > 0`,
`q ≤ t ≤ R`). (i) `formalRadialWordJet B (e+1) k J w' q t z = ∑ b ∈ range J,
jet w' (fun x => radialPower (… - b) t * formalTerm B (e+1) k b q t x) y`: congruence on the
box by `radialWordPartial_eq` (`RadialSlow.lean:247`) and `complexProfileJet_congr`, then
`complexProfileJet_sum` and `complexProfileJet_const_mul`. (ii) `formalJetDerivative B e k J
word q t z` is the jet of `fun x => c * ∑ b, (rp_b * formalTerm b x) * radialSlowPartial (J-b) x`
with `c = radialPower (A.degree e) t / t`: pull out `c`, split the sum, commute each
product and apply `complexProfileJet_mul` (`JetLeibniz.lean:131`), which pairs the
partial sum with `selectedJetWord word s` and the term with the complement. (iii) Unfold
`infiniteWordDerivative`, distribute, `Finset.sum_comm`, `ring`. -/
/-- The residual of the differentiated triangular equation against a formal
truncation splits into the previous infinite jets minus their formal
truncations and the substitution remainder of the nonprimitive jets.
Source: `06-additive.tex:978–994`. -/
theorem infinite_residual_split (T : InfiniteRadialCoefficientJets C) (U : InfiniteWordJets S p)
    (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length) (J : ℕ)
    (word : List (Fin (S.count + 1 + p))) {q t : ℝ} (hq : C.threshold < q) (hqt : q ≤ t)
    {z : ComplexSpace (S.count + 1 + p)} (hz : z ∈ C.zeroProfileBox) :
    infiniteWordDerivative A T.value U e k word q t z - formalJetDerivative B e k J word q t z =
      radialPower (A.degree e) t / (t : ℂ) *
        ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          T.value q e (selectedJetWord word s) t z *
            (U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z -
              formalRadialWordJet B (e.val + 1) k J (selectedJetWord word (Finset.univ \ s)) q t z) +
      radialPower (A.degree e) t / (t : ℂ) *
        ∑ b ∈ Finset.range J, ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          (T.value q e (selectedJetWord word s) t z -
            complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t)
              (zeroPositiveArguments S z)) *
          complexProfileJet (selectedJetWord word (Finset.univ \ s))
            (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
              formalTerm B (e.val + 1) k b q t x) (zeroPositiveArguments S z) := by
  classical
  let y := zeroPositiveArguments S z
  have hy : y ∈ C.box t := zeroPos_mem_box C hz t
  have hU : IsOpen (C.box t) := isOpen_coefBox C t
  have hq0 : 0 < q := lt_trans (by linarith [C.threshold_large]) hq
  have hik : e.val + 1 ≤ k := by omega
  have hterm (b : ℕ) :
      AnalyticOnNhd ℂ
        (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
          formalTerm B (e.val + 1) k b q t x) (C.box t) := by
    intro x hx
    exact analyticAt_const.mul
      (analyticOnNhd_formalTerm C hik hk b hq0 hqt le_rfl x hx)
  have hpartial (b : ℕ) :
      AnalyticOnNhd ℂ (radialSlowPartial A e (J - b) q t) (C.box t) :=
    analyticOnNhd_radialSlowPartial C e (J - b) hq0 hqt le_rfl
  have hradialJet (v : List (Fin (S.count + 1 + p))) :
      formalRadialWordJet B (e.val + 1) k J v q t z =
        ∑ b ∈ Finset.range J,
          complexProfileJet v
            (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
              formalTerm B (e.val + 1) k b q t x) y := by
    unfold formalRadialWordJet
    rw [complexProfileJet_congr hU
      (fun x hx => radialWordPartial_eq C hik hk J hq0 hqt le_rfl hx) v y hy]
    unfold formalWord
    rw [complexProfileJet_sum hU (s := Finset.range J)
      (hf := fun b _ => hterm b) v hy]
  let f (b : ℕ) (x : ComplexSpace (S.count + 1 + p)) : ℂ :=
    radialSlowPartial A e (J - b) q t x *
      (radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
        formalTerm B (e.val + 1) k b q t x)
  have hf (b : ℕ) : AnalyticOnNhd ℂ (f b) (C.box t) := by
    intro x hx
    dsimp [f]
    exact (hpartial b x hx).mul (hterm b x hx)
  have hsumf : AnalyticOnNhd ℂ (fun x => ∑ b ∈ Finset.range J, f b x) (C.box t) := by
    intro x hx
    exact Finset.analyticAt_fun_sum _ fun b hb => hf b x hx
  have hderivFun :
      (fun x => formalWordDeriv B e k J q t x) =
        fun x => radialPower (A.degree e) t / (t : ℂ) *
          ∑ b ∈ Finset.range J, f b x := by
    funext x
    unfold formalWordDeriv
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    dsimp [f]
    ring
  have hderivJet :
      formalJetDerivative B e k J word q t z =
        radialPower (A.degree e) t / (t : ℂ) *
          ∑ b ∈ Finset.range J,
            ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
              complexProfileJet (selectedJetWord word s)
                (radialSlowPartial A e (J - b) q t) y *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
                  formalTerm B (e.val + 1) k b q t x) y := by
    unfold formalJetDerivative
    change complexProfileJet word (formalWordDeriv B e k J q t) y = _
    rw [show formalWordDeriv B e k J q t =
        (fun x => radialPower (A.degree e) t / (t : ℂ) *
          ∑ b ∈ Finset.range J, f b x) from hderivFun]
    rw [complexProfileJet_const_mul hU hsumf _ word y hy]
    rw [complexProfileJet_sum hU (s := Finset.range J)
      (hf := fun b _ => hf b) word hy]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    dsimp [f]
    exact complexProfileJet_mul hU (hpartial b) (hterm b) word hy
  unfold infiniteWordDerivative
  rw [hderivJet]
  simp_rw [hradialJet]
  have hfinite :
      (∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        T.value q e (selectedJetWord word s) t z *
          U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z) -
        (∑ b ∈ Finset.range J, ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t) y *
            complexProfileJet (selectedJetWord word (Finset.univ \ s))
              (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
                formalTerm B (e.val + 1) k b q t x) y) =
      (∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        T.value q e (selectedJetWord word s) t z *
          (U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z -
            ∑ b ∈ Finset.range J,
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
                  formalTerm B (e.val + 1) k b q t x) y)) +
        ∑ b ∈ Finset.range J, ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
          (T.value q e (selectedJetWord word s) t z -
            complexProfileJet (selectedJetWord word s) (radialSlowPartial A e (J - b) q t) y) *
            complexProfileJet (selectedJetWord word (Finset.univ \ s))
              (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
                formalTerm B (e.val + 1) k b q t x) y := by
    exact finite_residual_sum_identity
      (Finset.univ : Finset (Fin word.length)).powerset (Finset.range J)
      (fun s => T.value q e (selectedJetWord word s) t z)
      (fun s => U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z)
      (fun b s => complexProfileJet (selectedJetWord word s)
        (radialSlowPartial A e (J - b) q t) y)
      (fun b s => complexProfileJet (selectedJetWord word (Finset.univ \ s))
        (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
          formalTerm B (e.val + 1) k b q t x) y)
  calc
    _ = radialPower (A.degree e) t / (t : ℂ) *
          ((∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
            T.value q e (selectedJetWord word s) t z *
              U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z) -
            ∑ b ∈ Finset.range J, ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
              complexProfileJet (selectedJetWord word s)
                (radialSlowPartial A e (J - b) q t) y *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
                  formalTerm B (e.val + 1) k b q t x) y) := by
      rw [← mul_sub]
    _ = radialPower (A.degree e) t / (t : ℂ) *
          ((∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
            T.value q e (selectedJetWord word s) t z *
              (U (e.val + 1) k (selectedJetWord word (Finset.univ \ s)) q t z -
                ∑ b ∈ Finset.range J,
                  complexProfileJet (selectedJetWord word (Finset.univ \ s))
                    (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
                      formalTerm B (e.val + 1) k b q t x) y)) +
            ∑ b ∈ Finset.range J, ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
              (T.value q e (selectedJetWord word s) t z -
                complexProfileJet (selectedJetWord word s)
                  (radialSlowPartial A e (J - b) q t) y) *
              complexProfileJet (selectedJetWord word (Finset.univ \ s))
                (fun x => radialPower (slowWordDegree A.degree (e.val + 1) k - b) t *
                  formalTerm B (e.val + 1) k b q t x) y) := by
      rw [hfinite]
    _ = _ := by rw [mul_add]

end Hilbert16.AdditiveA
