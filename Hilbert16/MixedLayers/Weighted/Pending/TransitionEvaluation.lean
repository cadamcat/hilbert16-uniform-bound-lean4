import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.WeightedDomainOpen
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueSmooth
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartLogSmooth
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagFreeLogExp
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.Retest.FormalArray
/-!
# Evaluation of the transition formulas of a charge chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem transition_mem_atoms_sum {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (a : PacketAtom C) (fs : List (PacketFormula C)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
      change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
      simp only [List.mem_append, ih, List.mem_cons]
      aesop

private theorem transition_eval_sum {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      change f.eval v x + (PacketFormula.sum fs).eval v x = _
      rw [ih]
      rfl

private theorem transition_regular_sum {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
      change f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x ↔ _
      simp only [ih, List.mem_cons, forall_eq_or_imp]

private theorem complexIndependentJet_congr_on {d : ℕ}
    {f g : ComplexSpace d → ℂ} {O : Set (ComplexSpace d)}
    (hO : IsOpen O) (hfg : EqOn f g O) :
    ∀ word' : List (ComplexDerivativeSlot d), EqOn (complexIndependentJet word' f)
      (complexIndependentJet word' g) O
  | [] => hfg
  | (slot, direction) :: rest => fun z hz => by
      have hev : Filter.EventuallyEq (nhds z) (complexIndependentJet rest f)
          (complexIndependentJet rest g) := by
        filter_upwards [hO.mem_nhds hz] with y hy
        exact complexIndependentJet_congr_on hO hfg rest hy
      show fderiv ℝ (complexIndependentJet rest f) z _ =
        fderiv ℝ (complexIndependentJet rest g) z _
      rw [hev.fderiv_eq]

private theorem liftedFunction_value_transport {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (e : g = h) (r : g.Representative)
    (x : ComplexSpace d) : g.value r x = h.value (e ▸ r) x := by
  cases e
  rfl

private theorem flagLogStep_iterate_stable_local {m k : ℕ} (F : FlagSignature m k)
    (B : ComplexSpace m) (lam : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagLogStep F B lam)^[d + 1] 0 i = (flagLogStep F B lam)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagLogStep F B lam
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagLogStep F B lam (T^[d + 1] 0) i = flagLogStep F B lam (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagLogStep, hfree]
      · simp only [flagLogStep, dif_neg hfree]
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

private theorem flagLogVector_fixed_local {m k : ℕ} (F : FlagSignature m k)
    (B : ComplexSpace m) (lam : ComplexSpace k) :
    flagLogStep F B lam (flagLogVector F B lam) = flagLogVector F B lam := by
  have hstable : ∀ j : Fin m,
      (flagLogStep F B lam)^[m + 1] 0 j = (flagLogStep F B lam)^[m] 0 j := by
    intro j
    exact flagLogStep_iterate_stable_local F B lam m j (by simp)
  funext j
  simpa only [flagLogVector, Function.iterate_succ_apply'] using hstable j

private theorem flagLogVector_free_local {m k : ℕ} (F : FlagSignature m k)
    (B : ComplexSpace m) (lam : ComplexSpace k) (l : Fin k) :
    flagLogVector F B lam (F.freeNode l) = lam l := by
  classical
  have hstep (L : Fin m → ℂ) : flagLogStep F B lam L (F.freeNode l) = lam l := by
    have hmem : F.freeNode l ∈ Set.range F.freeNode := ⟨l, rfl⟩
    rw [flagLogStep, dif_pos hmem]
    congr 1
    apply F.freeNode.injective
    exact Classical.choose_spec hmem
  have hm : 0 < m := by
    exact Nat.lt_of_le_of_lt (Nat.zero_le (F.freeNode l).val) (F.freeNode l).isLt
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  change (flagLogStep F B lam)^[m' + 1] 0 (F.freeNode l) = lam l
  rw [Function.iterate_succ_apply']
  exact hstep ((flagLogStep F B lam)^[m'] 0)

private theorem flagScaleStep_fixed_unique_local {m k : ℕ} (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    (hZ : flagScaleStep F B X Z = Z) : flagScaleVector F B X = Z := by
  let T := flagScaleStep F B X
  have hiter : ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val → T^[d] 0 i = Z i := by
    intro d
    induction d with
    | zero =>
        intro i hi
        omega
    | succ d ih =>
        intro i hi
        have hleft : (T^[d + 1] 0) i = T (T^[d] 0) i := by
          exact congrFun (Function.iterate_succ_apply' T d 0) i
        rw [hleft]
        have hstep : T (T^[d] 0) i = T Z i := by
          change flagScaleStep F B X (T^[d] 0) i = flagScaleStep F B X Z i
          by_cases hfree : i ∈ Set.range F.freeNode
          · simp [flagScaleStep, hfree]
          · simp only [flagScaleStep, dite_eq_right hfree]
            apply congrArg Complex.exp
            apply congrArg (fun z : ℂ => z + B i)
            apply Finset.sum_congr rfl
            intro j _
            by_cases hji : j ≤ i
            · have hzero := F.triangular i j hji
              simp [hzero]
            · have hij : i < j := lt_of_not_ge hji
              have hdj : m - d ≤ j.val := by
                have hval : i.val < j.val := by
                  simpa only [Fin.lt_def] using hij
                omega
              rw [ih j hdj]
        calc
          T (T^[d] 0) i = T Z i := hstep
          _ = Z i := congrFun hZ i
  funext i
  change T^[m] 0 i = Z i
  exact hiter m i (by omega)

private theorem chart_exp_flagLogarithms (E : FlagChartExtension D) (t : FlagLift F)
    {x : ComplexSpace (n + k)} (hx : x ∈ flagLogDomain E t) (i : Fin m) :
    Complex.exp (flagLogarithms E t x i) = flagScales E x i := by
  let B := E.background (complexOrdinaryPart x)
  let lam := flagFreeLog t x
  let L := flagLogVector F B lam
  let Z : Fin m → ℂ := fun j => Complex.exp (L j)
  have hLfixed := flagLogVector_fixed_local F B lam
  have hZfixed : flagScaleStep F B (complexFreePart x) Z = Z := by
    funext j
    by_cases hfree : j ∈ Set.range F.freeNode
    · obtain ⟨l, hl⟩ := hfree
      subst j
      have hlog : L (F.freeNode l) = lam l := by
        simpa [L, lam] using flagLogVector_free_local F B lam l
      have hmem : F.freeNode l ∈ Set.range F.freeNode := ⟨l, rfl⟩
      calc
        flagScaleStep F B (complexFreePart x) Z (F.freeNode l) =
            complexFreePart x l := by
          rw [flagScaleStep, dif_pos hmem]
          congr 1
          apply F.freeNode.injective
          exact Classical.choose_spec hmem
        _ = Z (F.freeNode l) := by
          change x (Fin.natAdd n l) = Complex.exp (L (F.freeNode l))
          rw [hlog]
          exact (exp_flagFreeLog t hx.1 l).symm
    · have hlog : L j = ∑ q, (F.coefficient j q : ℂ) * Complex.exp (L q) + B j := by
        have h := (congrFun hLfixed j).symm
        change L j =
          (if hj : j ∈ Set.range F.freeNode then lam (Classical.choose hj)
            else ∑ q, (F.coefficient j q : ℂ) * Complex.exp (L q) + B j) at h
        rw [dif_neg hfree] at h
        exact h
      simp only [flagScaleStep, dite_eq_right hfree, Z]
      exact (congrArg Complex.exp hlog).symm
  have hunique := flagScaleStep_fixed_unique_local F B (complexFreePart x) Z hZfixed
  have hvalue : Complex.exp (L i) = flagScaleVector F B (complexFreePart x) i := by
    simpa [Z] using (congrFun hunique i).symm
  simpa [L, B, lam, flagLogarithms, flagScales] using hvalue

private theorem MixedWeightedChart.prefixRaw_value (X : MixedWeightedChart word A)
    (sign : Bool) (α : PacketLabel m) (r : (X.prefixRaw sign α).Representative)
    (x : ComplexSpace (n + k)) :
    (X.prefixRaw sign α).value r x =
      if α.1.val ≤ X.lead.val then X.centralValue x
      else if hν : 0 ≤ X.charge α.2 then
        if α.1.val < X.binLimit then
          X.weightedValue _ hν (bandStage X.binNode α.1.val) α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2 x
        else (X.rawPres _ hν true (X.finalBin α.2)).extract α.1.val
          (Nat.lt_succ_iff.mp α.1.isLt) α.2 x
      else 0 := by
  classical
  by_cases hlead : α.1.val ≤ X.lead.val
  · have hraw : X.prefixRaw sign α = X.centralLifted := by
      unfold MixedWeightedChart.prefixRaw
      simp [hlead]
    calc
      (X.prefixRaw sign α).value r x = X.centralLifted.value (hraw ▸ r) x :=
        liftedFunction_value_transport hraw r x
      _ = X.centralValue x := by
        simp [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction]
      _ = _ := by simp [hlead]
  · by_cases hν : 0 ≤ X.charge α.2
    · by_cases hbin : α.1.val < X.binLimit
      · let g := smoothLifted (FlagLift F) (n + k)
          (X.weightedDomain _ hν (bandStage X.binNode α.1.val) α.1.val)
          (X.weightedValue _ hν (bandStage X.binNode α.1.val) α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2)
          (X.isOpen_weightedDomain _ hν _ _)
          (X.contDiffOn_weightedValue _ hν (bandStage X.binNode α.1.val) α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2)
        have hraw : X.prefixRaw sign α = g := by
          unfold MixedWeightedChart.prefixRaw
          simp [hlead, hν, hbin, g]
        calc
          (X.prefixRaw sign α).value r x = g.value (hraw ▸ r) x :=
            liftedFunction_value_transport hraw r x
          _ = X.weightedValue _ hν (bandStage X.binNode α.1.val) α.1.val
                (Nat.lt_succ_iff.mp α.1.isLt) α.2 x := rfl
          _ = _ := by simp [hlead, hν, hbin]
      · let g := ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
          ((X.rawPres _ hν true (X.finalBin α.2)).extractDomain α.1.val)
          ((X.rawPres _ hν true (X.finalBin α.2)).extract α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2)
          ((X.rawPres _ hν true (X.finalBin α.2)).isOpen_extractDomain α.1.val)
          ((X.rawPres _ hν true (X.finalBin α.2)).analyticOnNhd_extract α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2)
        have hraw : X.prefixRaw sign α = g := by
          unfold MixedWeightedChart.prefixRaw
          rw [if_neg hlead, dif_pos hν, if_neg hbin]
        calc
          (X.prefixRaw sign α).value r x = g.value (hraw ▸ r) x :=
            liftedFunction_value_transport hraw r x
          _ = (X.rawPres _ hν true (X.finalBin α.2)).extract α.1.val
                (Nat.lt_succ_iff.mp α.1.isLt) α.2 x := rfl
          _ = _ := by simp [hlead, hν, hbin]
    · have hraw : X.prefixRaw sign α = zeroLifted (FlagLift F) (n + k) := by
        unfold MixedWeightedChart.prefixRaw
        rw [if_neg hlead, dif_neg hν]
      calc
        (X.prefixRaw sign α).value r x =
            (zeroLifted (FlagLift F) (n + k)).value (hraw ▸ r) x :=
              liftedFunction_value_transport hraw r x
        _ = 0 := rfl
        _ = _ := by simp [hlead, hν]

private theorem MixedWeightedChart.raw_value (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (sign : Bool) (α : PacketLabel m)
    (r : (((X.jet array).toCore X.nodes_pos).raw sign α).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (((X.jet array).toCore X.nodes_pos).raw sign α).domain r) :
    (((X.jet array).toCore X.nodes_pos).raw sign α).value r x = X.rawFun array sign α x := by
  classical
  let tree := (X.jet array).tree
  have hrawdef :
      (((X.jet array).toCore X.nodes_pos).raw sign α) =
        mixedRaw X.centralLifted tree X.prefixRaw sign α := rfl
  let r' : (mixedRaw X.centralLifted tree X.prefixRaw sign α).Representative := hrawdef ▸ r
  calc
    (((X.jet array).toCore X.nodes_pos).raw sign α).value r x =
        (mixedRaw X.centralLifted tree X.prefixRaw sign α).value r' x := by
          simpa [r'] using liftedFunction_value_transport hrawdef r x
    _ = X.rawFun array sign α x := by
      by_cases hroot : α.1 = 0
      · have hraw : mixedRaw X.centralLifted tree X.prefixRaw sign α = X.centralLifted := by
          unfold mixedRaw
          exact if_pos hroot
        calc
          (mixedRaw X.centralLifted tree X.prefixRaw sign α).value r' x =
              X.centralLifted.value (hraw ▸ r') x := liftedFunction_value_transport hraw r' x
          _ = X.centralValue x := by
            simp [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction]
          _ = X.rawFun array sign α x := by simp [MixedWeightedChart.rawFun, hroot]
      · by_cases habsent : labelAbsent (tree) sign α
        · have hraw : mixedRaw X.centralLifted tree X.prefixRaw sign α =
              zeroLifted (FlagLift F) (n + k) := by
            unfold mixedRaw
            rw [if_neg hroot, if_pos habsent]
          have habsent' : labelAbsent (X.jet array).tree sign α := by
            simpa [tree] using habsent
          calc
            (mixedRaw X.centralLifted tree X.prefixRaw sign α).value r' x =
                (zeroLifted (FlagLift F) (n + k)).value (hraw ▸ r') x :=
                  liftedFunction_value_transport hraw r' x
            _ = 0 := rfl
            _ = X.rawFun array sign α x := by
              simp [MixedWeightedChart.rawFun, hroot, habsent']
        · by_cases hleaf : α.1 = Fin.last m
          · let c := flagCoefficient
              ((tree.array sign).coeff (exponentOfCoordinates m (leafExponent α hleaf)))
            have hraw : mixedRaw X.centralLifted tree X.prefixRaw sign α =
                ordinaryCoefficientLift c (FlagLift F) := by
              unfold mixedRaw
              rw [if_neg hroot, if_neg habsent, dif_pos hleaf]
            calc
              (mixedRaw X.centralLifted tree X.prefixRaw sign α).value r' x =
                  (ordinaryCoefficientLift c (FlagLift F)).value (hraw ▸ r') x :=
                    liftedFunction_value_transport hraw r' x
              _ = c.value (complexOrdinaryPart x) := rfl
              _ = X.rawFun array sign α x := by
                have hm : m ≠ 0 := by
                  intro hm
                  apply hroot
                  rw [hleaf, hm]
                  simp
                have habsent' : ¬labelAbsent (X.jet array).tree sign α := by
                  simpa [tree] using habsent
                unfold MixedWeightedChart.rawFun
                simp [tree, hroot, habsent', hleaf, hm, c]
          · have hraw : mixedRaw X.centralLifted tree X.prefixRaw sign α = X.prefixRaw sign α := by
              unfold mixedRaw
              rw [if_neg hroot, if_neg habsent, dif_neg hleaf]
            let r'' : (X.prefixRaw sign α).Representative := hraw ▸ r'
            have habsent' : ¬labelAbsent (X.jet array).tree sign α := by
              simpa [tree] using habsent
            calc
              (mixedRaw X.centralLifted tree X.prefixRaw sign α).value r' x =
                  (X.prefixRaw sign α).value r'' x := by
                    simpa [r''] using liftedFunction_value_transport hraw r' x
              _ = X.rawFun array sign α x := by
                    exact (X.prefixRaw_value sign α r'' x).trans (by
                      by_cases hν : 0 ≤ X.charge α.2
                      · by_cases hlead : α.1.val ≤ X.lead.val
                        · simp [MixedWeightedChart.rawFun, hroot, habsent', hleaf, hν, hlead]
                        · by_cases hbin : α.1.val < X.binLimit
                          · simp [MixedWeightedChart.rawFun, hroot, habsent', hleaf, hν, hlead, hbin]
                          · simp [MixedWeightedChart.rawFun, hroot, habsent', hleaf, hν, hlead, hbin]
                      · by_cases hlead : α.1.val ≤ X.lead.val
                        · simp [MixedWeightedChart.rawFun, hroot, habsent', hleaf, hν, hlead]
                        · simp [MixedWeightedChart.rawFun, hroot, habsent', hleaf, hν, hlead])


/- Proof sketch. As `layer_transitionEvaluation` (OneRateLayers/Pending/LayerTransitionEvaluation.lean): atoms of
`PacketFormula.transition` are the raw atom of the label, the raw atoms of the children `c ∈ terms` and the logarithm atom
`(sign, band, band)`; their domains on the fringe come from the plan's uses (`buildInitialSourcePlan` keeps the request's
uses; `fitPlanRoom` keeps them). At `z` take the intersection of the local representative neighbourhoods; the raw
values of the core are `X.rawFun array` (unfold `FlagRawJet.toCore`, `MixedWeightedChart.jet`, `mixedRaw`,
`MixedWeightedChart.prefixRaw`, `centralLifted`, `smoothLifted`, `ExactZeroCharts.holomorphicLiftedFunction`, `zeroLifted`,
`ordinaryCoefficientLift`), and `exp (logarithm atom) = flagScales X.extension` (`exp_flagLogarithms`). So the formula
evaluates to `X.transitionFun array t terms` near `T.input z` and the jets agree. `RegularAt`: no `inv`. -/
/-- The transition formulas of a re-evaluated weighted charge chart evaluate, on the fringe, to the jets of the
transition remainder. Source: `08-mixed.tex:1138–1225`.
The fringe is used on the common coverage window of the family.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem MixedWeightedChart.transitionEvaluation (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (H : RateThreshold m)
    (cover : ∀ i (z : ℂ), (T.test i).InWindow H z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) (i : ι) :
    ∃ ev : FormulaEvaluation (E' i) (PacketFormula.transition t.sign t.band t.prefixValues
        ((X.plan array R').truncation t ht).terms.toList)
        ((T.test i).admittedRegion H t.sign t.band .fringe),
      ∀ word' z, z ∈ ((T.test i).admittedRegion H t.sign t.band .fringe) →
        ev.jet word' z = complexIndependentJet word'
          (X.transitionFun array t ((X.plan array R').truncation t ht).terms) ((T.test i).input z) := by
  classical
  let P := X.plan array R'
  let Q := P.truncation t ht
  let f : PacketFormula ((X.jet array).toCore X.nodes_pos) :=
    PacketFormula.transition t.sign t.band t.prefixValues Q.terms.toList
  have ht0 : t ∈ (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').working.transitions := by
    simpa [P, MixedWeightedChart.plan, fitPlanRoom, shrinkPlanRoom, raisePlanJetOrder] using ht
  have parent_requested :
      (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ P.working.labels := by
    have h := (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').parent_requested t ht0
    simpa [P, MixedWeightedChart.plan, fitPlanRoom, shrinkPlanRoom, raisePlanJetOrder] using h
  have atoms : ∀ a, a ∈ f.atoms →
      a = .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∨
        ∃ c ∈ Q.terms, a = .logarithm t.sign t.band t.band ∨
          a = .raw t.sign (PacketLabel.child t.band t.prefixValues c) := by
    intro a ha
    simpa [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, transition_mem_atoms_sum] using ha
  have domains : ∀ a, a ∈ f.atoms →
      ((T.test i).admittedRegion H t.sign t.band .fringe) ⊆ a.domain (E' i) := by
    intro a ha
    rcases atoms a ha with rfl | ⟨c, hc, rfl | rfl⟩
    · intro z hz
      exact transition_parent_domain (seed i) (E' i) (hE i).domain t parent_requested H (cover i) hz
    · exact fun z hz => hz.1.1
    · exact transition_child_domain (seed i) (E' i) (hE i).domain t c (P.child_use t ht c hc) H (cover i)
  let ev : FormulaEvaluation (E' i) f ((T.test i).admittedRegion H t.sign t.band .fringe) := by
    refine { atom_domains := domains, jet := (fun word' z => complexIndependentJet word'
      (X.transitionFun array t Q.terms) ((T.test i).input z)), local_formula := ?_ }
    intro z hz
    let entries := f.atoms.toFinset
    let r : ∀ a : entries, RepresentativeAt a.val.function
        ((a.val.evaluation (E' i)).lift) ((T.test i).input z) := fun a =>
      Classical.choose ((a.val.evaluation (E' i)).sample_representative
        (domains a.val (by simpa only [entries, List.mem_toFinset] using a.property) hz))
    let W : Set (ComplexSpace (n + k)) := ⋂ a : entries,
      a.val.function.domain (r a).representative
    let v : PacketAtom ((X.jet array).toCore X.nodes_pos) → ComplexSpace (n + k) → ℂ :=
      fun a x => if ha : a ∈ f.atoms then
        let a' : entries := ⟨a, by simpa only [entries, List.mem_toFinset] using ha⟩
        a.function.value (r a').representative x
      else 0
    have hW : IsOpen W := isOpen_iInter_of_finite fun a =>
      a.val.function.domain_open (r a).representative
    have hzW : (T.test i).input z ∈ W := mem_iInter.mpr fun a => (r a).contains
    have hWdomain : ∀ a : entries, ∀ x ∈ W,
        x ∈ a.val.function.domain (r a).representative := fun a x hx =>
      mem_iInter.mp hx a
    have v_eq : ∀ a (ha : a ∈ f.atoms) x,
        v a x = a.function.value
          (r ⟨a, by simpa only [entries, List.mem_toFinset] using ha⟩).representative x := by
      intro a ha x
      simp [v, entries, ha]
    have hformula : ∀ x ∈ W, f.eval v x = X.transitionFun array t Q.terms x := by
      intro x hx
      have hparentAtom :
          (PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) ∈ f.atoms := by
        simp [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.atoms, transition_mem_atoms_sum]
      let parentAtom : PacketAtom ((X.jet array).toCore X.nodes_pos) :=
        .raw t.sign ⟨t.band.castSucc, t.prefixValues⟩
      let parentEntry : entries := ⟨parentAtom,
        by simpa only [entries, List.mem_toFinset] using hparentAtom⟩
      have hparent : v (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩) x =
          X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x := by
        rw [v_eq _ hparentAtom]
        exact X.raw_value array t.sign _ (r parentEntry).representative x
          (hWdomain parentEntry x hx)
      let transitionTerm : ℝ → PacketFormula ((X.jet array).toCore X.nodes_pos) := fun c =>
        PacketFormula.mul
          (PacketFormula.exp
            (PacketFormula.mul (.constant (-(c : ℂ)))
              (PacketFormula.exp (.atom (.logarithm t.sign t.band t.band)))))
          (.atom (.raw t.sign (PacketLabel.child t.band t.prefixValues c)))
      have termAtoms (c : ℝ) :
          (PacketAtom.logarithm t.sign t.band t.band) ∈ (transitionTerm c).atoms ∧
          (PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues c)) ∈
            (transitionTerm c).atoms := by
        simp [transitionTerm, PacketFormula.atoms]
      have hchild : ∀ c ∈ Q.terms,
          v (.raw t.sign (PacketLabel.child t.band t.prefixValues c)) x =
            X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x := by
        intro c hc
        let childAtom : PacketAtom ((X.jet array).toCore X.nodes_pos) :=
          .raw t.sign (PacketLabel.child t.band t.prefixValues c)
        have hchildAtom :
            childAtom ∈ f.atoms := by
          simp only [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
            PacketFormula.atoms, transition_mem_atoms_sum, List.mem_append, List.not_mem_nil]
          have hsum : childAtom ∈
              (PacketFormula.sum (Q.terms.toList.map transitionTerm)).atoms := by
            exact (transition_mem_atoms_sum childAtom _).2
              ⟨transitionTerm c, List.mem_map.mpr ⟨c, by simpa using hc, rfl⟩,
                (termAtoms c).2⟩
          exact Or.inr (Or.inr ((transition_mem_atoms_sum childAtom _).mp hsum))
        let childEntry : entries := ⟨childAtom,
          by simpa only [entries, List.mem_toFinset] using hchildAtom⟩
        rw [v_eq _ hchildAtom]
        exact X.raw_value array t.sign _ (r childEntry).representative x
          (hWdomain childEntry x hx)
      by_cases hterms : Q.terms = ∅
      · simp [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.eval, PacketFormula.sum, hterms, hparent,
          MixedWeightedChart.transitionFun]
      · have hlogAtom : (PacketAtom.logarithm t.sign t.band t.band) ∈ f.atoms := by
          obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hterms
          simp only [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
            PacketFormula.atoms, transition_mem_atoms_sum, List.mem_append, List.not_mem_nil]
          have hsum : (PacketAtom.logarithm t.sign t.band t.band) ∈
              (PacketFormula.sum (Q.terms.toList.map transitionTerm)).atoms := by
            exact (transition_mem_atoms_sum _ _).2
              ⟨transitionTerm c, List.mem_map.mpr ⟨c, by simpa using hc, rfl⟩,
                (termAtoms c).1⟩
          exact Or.inr (Or.inr
            ((transition_mem_atoms_sum (.logarithm t.sign t.band t.band) _).mp hsum))
        let logEntry : entries := ⟨.logarithm t.sign t.band t.band,
          by simpa only [entries, List.mem_toFinset] using hlogAtom⟩
        have hlogtag : (r logEntry).representative = (E' i).lift t.sign t.band := by
          rw [← (E' i).logarithm_lift t.sign t.band t.band]
          exact (r logEntry).same_lift
        have hlogdomain : x ∈ flagLogDomain X.extension ((E' i).lift t.sign t.band) := by
          have h := hWdomain logEntry x hx
          change x ∈ flagLogDomain X.extension (r logEntry).representative at h
          rw [hlogtag] at h
          exact h
        have hlog : Complex.exp (v (.logarithm t.sign t.band t.band) x) =
            flagScales X.extension x t.band := by
          rw [v_eq _ hlogAtom]
          change Complex.exp (flagLogarithms X.extension (r logEntry).representative x t.band) = _
          rw [hlogtag]
          exact chart_exp_flagLogarithms X.extension ((E' i).lift t.sign t.band)
            hlogdomain t.band
        simp only [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.eval, transition_eval_sum, List.map_map, Function.comp_def,
          Finset.sum_map_toList]
        rw [hparent, hlog]
        simp only [MixedWeightedChart.transitionFun, sub_eq_add_neg, neg_one_mul]
        congr 1
        apply congrArg Neg.neg
        apply Finset.sum_congr rfl
        intro c hc
        rw [hchild c hc]
    refine ⟨W, v, hW, hzW, ?_, ?_, ?_⟩
    · intro a ha
      let a' : entries := ⟨a, by simpa only [entries, List.mem_toFinset] using ha⟩
      refine ⟨(r a').representative, (r a').same_lift, ?_, ?_⟩
      · intro x hx
        exact mem_iInter.mp hx a'
      · intro x hx
        simpa [v, entries, ha, a']
    · intro x _
      simp [f, PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
        PacketFormula.RegularAt, transition_regular_sum]
    · intro word'
      exact (complexIndependentJet_congr_on hW hformula word' hzW).symm
  refine ⟨ev, ?_⟩
  intro word' z hz
  rfl

end Hilbert16.MixedLayers
