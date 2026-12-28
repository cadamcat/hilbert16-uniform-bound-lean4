import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# Holomorphy of the lifted logarithms
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. First `fun x => flagFreeLog t x l` is analytic on `flagFreeLogDomain t`: for `none` it is `Complex.log` of a coordinate in the slit plane (`analyticAt_clog`); for `some P` compose `analyticAt_clog` twice (slow coordinate), `P.freeLog_analytic` at a point of `P.domain`, `Complex.exp`, division by a nonvanishing exponential and `analyticAt_clog` of a slit-plane ratio. The background part `E.background (complexOrdinaryPart x)` is analytic on the preimage of `E.domain` (`E.background_analytic` composed with the linear projection). Then by induction on the iterate count, every entry of `(flagLogStep F B lam)^[d] 0` is a finite sum/product/exp of analytic functions (the `dite` in `flagLogStep` is on `i` only, not on `x`). -/

private theorem analyticAt_clog {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log z :=
  (Complex.contDiffAt_log hz (n := ⊤)).analyticAt

private theorem analyticAt_log_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {x : V} (hf : AnalyticAt ℂ f x) (hfx : f x ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun y => Complex.log (f y)) x := by
  exact AnalyticAt.comp (f := f) (g := fun z : ℂ => Complex.log z) (x := x)
    (analyticAt_clog (z := f x) hfx) hf

private theorem analyticAt_flagFreeLog (t : FlagLift F) {x : ComplexSpace (n + k)}
    (hx : x ∈ flagFreeLogDomain t) (l : Fin k) :
    AnalyticAt ℂ (fun y : ComplexSpace (n + k) => flagFreeLog t y l) x := by
  classical
  cases t with
  | none =>
      have hslit : ∀ j : Fin k, x (Fin.natAdd n j) ∈ Complex.slitPlane := by
        simpa [flagFreeLogDomain] using hx
      change AnalyticAt ℂ (fun y : ComplexSpace (n + k) =>
        Complex.log (y (Fin.natAdd n l))) x
      exact analyticAt_log_comp
        ((ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd n l)).analyticAt x) (hslit l)
  | some P =>
      have hdomain :
          x (Fin.natAdd n (pathSmallestFree P)) ∈ Complex.slitPlane ∧
          Complex.log (x (Fin.natAdd n (pathSmallestFree P))) ∈ Complex.slitPlane ∧
          pathSlowCoordinate P x ∈ P.domain ∧
          ∀ j : Fin k,
            x (Fin.natAdd n j) /
              Complex.exp (P.freeLog (pathSlowCoordinate P x) j) ∈ Complex.slitPlane := by
        simpa [flagFreeLogDomain] using hx
      rcases hdomain with ⟨hcoord0, hlog0, hslow, hratio⟩
      let s : Fin (n + k) := Fin.natAdd n (pathSmallestFree P)
      have hcoord0a :
          AnalyticAt ℂ (fun y : ComplexSpace (n + k) => y s) x :=
        (ContinuousLinearMap.proj (R := ℂ) s).analyticAt x
      have hslow1 :
          AnalyticAt ℂ (fun y : ComplexSpace (n + k) => Complex.log (y s)) x :=
        analyticAt_log_comp hcoord0a hcoord0
      have hslowA : AnalyticAt ℂ (fun y : ComplexSpace (n + k) => pathSlowCoordinate P y) x := by
        change AnalyticAt ℂ (fun y : ComplexSpace (n + k) => Complex.log (Complex.log (y s))) x
        exact analyticAt_log_comp hslow1 hlog0
      have hfreeVector : AnalyticAt ℂ
          (fun y : ComplexSpace (n + k) => P.freeLog (pathSlowCoordinate P y)) x :=
        (P.freeLog_analytic (pathSlowCoordinate P x) hslow).comp hslowA
      have hfree : AnalyticAt ℂ
          (fun y : ComplexSpace (n + k) => P.freeLog (pathSlowCoordinate P y) l) x :=
        (analyticAt_pi_iff.mp hfreeVector) l
      have hcoord : AnalyticAt ℂ
          (fun y : ComplexSpace (n + k) => y (Fin.natAdd n l)) x :=
        (ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd n l)).analyticAt x
      have hexp : AnalyticAt ℂ
          (fun y : ComplexSpace (n + k) =>
            Complex.exp (P.freeLog (pathSlowCoordinate P y) l)) x := hfree.cexp'
      have hratioA : AnalyticAt ℂ
          (fun y : ComplexSpace (n + k) =>
            y (Fin.natAdd n l) / Complex.exp (P.freeLog (pathSlowCoordinate P y) l)) x :=
        hcoord.div hexp (Complex.exp_ne_zero _)
      have hlogratio : AnalyticAt ℂ
          (fun y : ComplexSpace (n + k) => Complex.log
            (y (Fin.natAdd n l) /
              Complex.exp (P.freeLog (pathSlowCoordinate P y) l))) x :=
        analyticAt_log_comp hratioA (hratio l)
      change AnalyticAt ℂ (fun y : ComplexSpace (n + k) =>
        P.freeLog (pathSlowCoordinate P y) l + Complex.log
          (y (Fin.natAdd n l) /
            Complex.exp (P.freeLog (pathSlowCoordinate P y) l))) x
      exact hfree.add hlogratio

private theorem analyticAt_complexOrdinaryPart {x : ComplexSpace (n + k)} :
    AnalyticAt ℂ (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) x := by
  apply analyticAt_pi_iff.mpr
  intro j
  change AnalyticAt ℂ (fun y : ComplexSpace (n + k) => y (Fin.castAdd k j)) x
  exact (ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd k j)).analyticAt x

private theorem analyticAt_flagLogStep (B : ComplexSpace (n + k) → ComplexSpace m)
    (lam : ComplexSpace (n + k) → ComplexSpace k)
    (A : ComplexSpace (n + k) → Fin m → ℂ) {x : ComplexSpace (n + k)}
    (hB : ∀ i, AnalyticAt ℂ (fun y => B y i) x)
    (hlam : ∀ l, AnalyticAt ℂ (fun y => lam y l) x)
    (hA : ∀ j, AnalyticAt ℂ (fun y => A y j) x) :
    ∀ i, AnalyticAt ℂ
      (fun y => flagLogStep F (B y) (lam y) (A y) i) x := by
  classical
  intro i
  by_cases hi : i ∈ Set.range F.freeNode
  · change AnalyticAt ℂ (fun y =>
      if h : i ∈ Set.range F.freeNode then lam y (Classical.choose h)
      else ∑ j, (F.coefficient i j : ℂ) * Complex.exp (A y j) + B y i) x
    simp only [dif_pos hi]
    exact hlam _
  · have hsum : AnalyticAt ℂ
        (fun y => ∑ j, (F.coefficient i j : ℂ) * Complex.exp (A y j)) x := by
      apply Finset.analyticAt_fun_sum
      intro j hj
      exact analyticAt_const.mul (hA j).cexp'
    change AnalyticAt ℂ (fun y =>
      if h : i ∈ Set.range F.freeNode then lam y (Classical.choose h)
      else ∑ j, (F.coefficient i j : ℂ) * Complex.exp (A y j) + B y i) x
    simp only [dif_neg hi]
    exact hsum.add (hB i)

private theorem analyticAt_flagLogIter
    (B : ComplexSpace (n + k) → ComplexSpace m)
    (lam : ComplexSpace (n + k) → ComplexSpace k)
    {x : ComplexSpace (n + k)}
    (hB : ∀ i, AnalyticAt ℂ (fun y => B y i) x)
    (hlam : ∀ l, AnalyticAt ℂ (fun y => lam y l) x)
    (d : ℕ) (A : ComplexSpace (n + k) → Fin m → ℂ)
    (hA : ∀ j, AnalyticAt ℂ (fun y => A y j) x) :
    ∀ i, AnalyticAt ℂ
      (fun y => ((flagLogStep F (B y) (lam y))^[d] (A y)) i) x := by
  induction d generalizing A with
  | zero =>
      intro i
      simpa using hA i
  | succ d ih =>
      intro i
      simpa only [Nat.add_one, Function.iterate_succ_apply', Function.comp_apply] using
        (analyticAt_flagLogStep (F := F) B lam
          (fun y => ((flagLogStep F (B y) (lam y))^[d] (A y))) hB hlam
          (ih A hA)) i

/-- Every entry of the lifted logarithm vector of a determination is holomorphic on its domain. -/
theorem analyticOnNhd_flagLogarithms (E : FlagChartExtension C) (t : FlagLift F) (i : Fin m) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => flagLogarithms E t x i) (flagLogDomain E t) := by
  intro x hx
  have hordinary : AnalyticAt ℂ (fun y : ComplexSpace (n + k) => complexOrdinaryPart y) x :=
    analyticAt_complexOrdinaryPart
  have hB : ∀ j : Fin m,
      AnalyticAt ℂ (fun y : ComplexSpace (n + k) =>
        E.background (complexOrdinaryPart y) j) x := by
    intro j
    exact (E.background_analytic j (complexOrdinaryPart x) hx.2).comp hordinary
  have hlam : ∀ l : Fin k,
      AnalyticAt ℂ (fun y : ComplexSpace (n + k) => flagFreeLog t y l) x := by
    intro l
    exact analyticAt_flagFreeLog t hx.1 l
  have hzero : ∀ j : Fin m, AnalyticAt ℂ (fun y : ComplexSpace (n + k) => (0 : ℂ)) x := by
    intro j
    exact analyticAt_const
  have hiter := analyticAt_flagLogIter
    (F := F) (B := fun y => E.background (complexOrdinaryPart y))
    (lam := fun y => flagFreeLog t y) (x := x) hB hlam m (fun _ => 0) hzero i
  simpa [flagLogarithms, flagLogVector] using hiter

end Hilbert16.OneRateLayers
