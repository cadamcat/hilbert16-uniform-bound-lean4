import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TriangularSourceFormulaValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Original Taylor room values of finite source formulas -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators
open Classical

section SourceValue

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem filterMap_lt_eq_filter_map {α : Type*} (l : Fin m) (f : Fin m → α)
    (xs : List (Fin m)) :
    xs.filterMap (fun q => if l < q then some (f q) else none) =
      (xs.filter (fun q => decide (l < q))).map f := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases hq : l < q
    · simp [hq, ih]
    · simp [hq, ih]

private theorem sum_filter_finRange {M : Type*} [AddCommMonoid M]
    (p : Fin m → Prop) [DecidablePred p] (f : Fin m → M) :
    (((List.finRange m).filter fun i => decide (p i)).map f).sum =
      ∑ i ∈ Finset.univ.filter p, f i := by
  have hnodup : ((List.finRange m).filter fun i => decide (p i)).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.sum_toFinset f hnodup]
  refine congrArg (Finset.sum · f) ?_
  ext i
  simp [decide_eq_true_eq]

private theorem eval_prod (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (fs.foldr PacketFormula.mul (.constant 1)).eval v x =
      (fs.map fun f => f.eval v x).prod := by
  induction fs with
  | nil => simp [PacketFormula.eval]
  | cons f fs ih => simp [PacketFormula.eval, ih]

private theorem eval_later (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) (l : Fin m) (g : Fin m → PacketFormula C) :
    (PacketFormula.sum ((List.finRange m).filterMap fun q =>
      if l < q then some (.mul (.constant (F.coefficient l q : ℂ)) (g q)) else none)).eval v x =
      ∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
        (F.coefficient l q : ℂ) * (g q).eval v x := by
  rw [filterMap_lt_eq_filter_map, formula_sum_eval]
  simp only [List.map_map, Function.comp_def, PacketFormula.eval]
  exact sum_filter_finRange (fun q => l < q) fun q =>
    (F.coefficient l q : ℂ) * (g q).eval v x

/-- At a free node the scale is the independent coordinate. At a dependent
node the flag equation and the strict triangular row reduce the value to
later scales, which the depth bound already determines. -/
private theorem triangular_scale_eval {sign : Bool} {band : Fin m}
    (S : CurrentRoom C sign band) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) (hx : x ∈ S.domain)
    (hbackground : ∀ q : Fin m, v (.background sign band q) x =
      (C.background sign band q).value (S.background q) x)
    (depth : ℕ) (l : Fin m) (hdepth : m - l.val ≤ depth) :
    (triangularSourceScaleFormula C sign band depth l).eval v x = S.scaleValue l x := by
  induction depth generalizing l with
  | zero =>
    have := l.isLt
    omega
  | succ depth ih =>
    rw [triangularSourceScaleFormula]
    split_ifs with hfree
    · simp only [PacketFormula.eval]
      exact (S.free_scale (Classical.choose hfree) x hx).symm.trans
        (congrArg (fun i => S.scaleValue i x) (Classical.choose_spec hfree))
    · simp only [PacketFormula.eval]
      rw [eval_later v x l (fun q => triangularSourceScaleFormula C sign band depth q)]
      have hlater : ∀ q : Fin m, l < q → m - q.val ≤ depth := by
        intro q hq
        have := q.isLt
        omega
      have hsum :
          ∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
            (F.coefficient l q : ℂ) *
              (triangularSourceScaleFormula C sign band depth q).eval v x =
          ∑ q ∈ Finset.univ.filter (fun q : Fin m => l < q),
            (F.coefficient l q : ℂ) * S.scaleValue q x :=
        Finset.sum_congr rfl fun q hq => by
          rw [ih q (hlater q (Finset.mem_filter.mp hq).2)]
      rw [hsum, hbackground l]
      simp only [CurrentRoom.scaleValue]
      rw [(S.flag_equations x hx).2 l hfree,
        triangular_sum l (fun q =>
          Complex.exp ((C.logarithm sign band q).value (S.logarithm q) x))]

private theorem eval_bandMonomial {sign : Bool} {band : Fin m} (μ : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (scale : Fin m → ℂ)
    (hscale : ∀ l : Fin m, (sourceScaleFormula C sign band l).eval v x = scale l) :
    (sourceBandMonomialFormula C sign band μ).eval v x =
      Complex.exp (-∑ l ∈ Finset.univ.filter (fun l : Fin m => band.val ≤ l.val),
        (μ l : ℂ) * scale l) := by
  unfold sourceBandMonomialFormula
  simp only [PacketFormula.eval]
  rw [formula_sum_eval]
  simp only [List.map_map, Function.comp_def, PacketFormula.eval]
  rw [sum_filter_finRange (fun l : Fin m => band ≤ l)
    (fun l => (-(μ l : ℂ)) * (sourceScaleFormula C sign band l).eval v x)]
  have hfilt : Finset.univ.filter (fun l : Fin m => band ≤ l) =
      Finset.univ.filter (fun l : Fin m => band.val ≤ l.val) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.le_def
  have hsign : ∀ l : Fin m,
      (-(μ l : ℂ)) * (sourceScaleFormula C sign band l).eval v x =
        -((μ l : ℂ) * scale l) := by
    intro l
    rw [hscale l]
    exact neg_mul (μ l : ℂ) (scale l)
  rw [hfilt, Finset.sum_congr rfl (fun l _ => hsign l), Finset.sum_neg_distrib]

private theorem eval_sourceTerm {sign : Bool} {band : Fin m}
    {terms : List (TaylorTerm m band.val)}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (val : TermValuation m band.val)
    (hfactors : ∀ f ∈ termFactors terms,
      v (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩) x = val.factor f)
    (hbackground : ∀ l : Fin m, v (.background sign band l) x = val.background l)
    (hscale : ∀ l : Fin m, (sourceScaleFormula C sign band l).eval v x = val.scale l)
    (τ : TaylorTerm m band.val) (hτ : τ ∈ terms) :
    (sourceTaylorTermFormula C sign band τ).eval v x = τ.value val := by
  unfold sourceTaylorTermFormula
  simp only [PacketFormula.eval]
  rw [eval_prod]
  simp only [List.map_map, Function.comp_def, PacketFormula.eval]
  have hfac : (τ.factors.map fun f =>
      v (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩) x).prod =
      (τ.factors.map val.factor).prod :=
    congrArg List.prod (List.map_congr_left fun f hf => hfactors f (mem_termFactors hτ hf))
  have hbg : (PacketFormula.sum (List.ofFn fun l : Fin m =>
      .mul (.constant (τ.background l : ℂ)) (.atom (.background sign band l)))).eval v x =
      ∑ l, (τ.background l : ℂ) * val.background l := by
    rw [formula_sum_eval, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [PacketFormula.eval, hbackground l]
  rw [hfac, hbg, eval_bandMonomial τ.rate v x val.scale hscale]
  simp [TaylorTerm.value]

end SourceValue

/-- Identify every original Taylor factor/background at the same point and
use the triangular scale value identity on the current room. Then evaluate
the unchanged term list using TaylorRoom.value_eq_seriesValue.
Source: 04-calculus.tex:315–354,407–452. -/
theorem sourceTaylorSeriesFormula_value {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (hx : x ∈ S.domain)
    (hbackground : ∀ l : Fin m, v (.background sign band l) x = (S.valuation x).background l)
    (hfactors : ∀ f ∈ termFactors terms,
      v (.backgroundRaw f.1 sign ⟨band.castSucc, f.2⟩) x = (S.valuation x).factor f) :
    (sourceTaylorSeriesFormula C sign band terms).eval v x = S.value x := by
  have hroom : x ∈ S.room.domain := ((S.mem_domain x).mp hx).1
  have hbgRoom : ∀ q : Fin m, v (.background sign band q) x =
      (C.background sign band q).value (S.room.background q) x := by
    intro q
    rw [hbackground q]
    rfl
  have hscale : ∀ l : Fin m, (sourceScaleFormula C sign band l).eval v x =
      (S.valuation x).scale l := by
    intro l
    rw [sourceScaleFormula]
    simpa [TaylorRoom.valuation, CurrentRoom.scaleValue] using
      triangular_scale_eval S.room v x hroom hbgRoom m l (Nat.sub_le m l.val)
  rw [sourceTaylorSeriesFormula, formula_sum_eval, List.map_map]
  simp only [Function.comp_def]
  rw [List.map_congr_left fun τ hτ =>
    eval_sourceTerm v x (S.valuation x) hfactors hbackground hscale τ hτ]
  rw [S.value_eq_seriesValue x, TaylorSeries.value, List.map_map]
  simp only [Function.comp_def, TaylorSeries.weight, mul_zero, Complex.exp_zero, one_mul]

end Hilbert16.ExponentialMonomial
