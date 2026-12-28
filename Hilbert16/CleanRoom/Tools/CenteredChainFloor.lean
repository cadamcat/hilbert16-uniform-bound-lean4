import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.PassiveEnumeration
import Hilbert16.CleanRoom.PhysicalFloor
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RawBalancedFloor
import Hilbert16.CleanRoom.Tools.RawChainFloor
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
/-! # The centered floor with its normalized residual chain

The new ordinary slot is centered and placed before the old
ordinary slots. The exponent and scale graph are unchanged. Each
added logarithmic row is either zero or the final ordinary residual
plus its centering constant. Source: `02-flags.tex:159–188`,
`05-elimination.tex:103–117,138–155,836–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V : Endpoint source}

/-- The selected normalized residual in the actual floor extension,
including the analytic row functions before any ordinary substitution. -/
structure ChainShape (R : FloorPlan I) where
  last : Option (Fin R.extension.freeCount)
  ordinary : Option (Fin R.extension.ordinaryCount)
  graph : ResidualGraph R.extension.signature (range R.extension.oldNode) last
  terminal : last = none ↔ ordinary ≠ none
  ordinaryFresh : ∀ j, ordinary = some j → j ∉ range R.extension.retainedOrdinary
  scalar : (Function.Surjective R.extension.oldNode ∧ ∃ j c, ordinary = some j ∧
      R.remainder = some (c,Pi.single j 1)) ∨
    ∃ first, first ∉ range R.extension.oldNode ∧ |R.exponent first| = 1 ∧
      (∀ j, j ∉ range R.extension.oldNode → first ≤ j ∧ (j ≠ first → R.exponent j = 0)) ∧
      R.remainder = some (0,0)
  row : ∀ i, i ∉ range R.extension.oldNode → i ∉ range R.extension.signature.freeNode →
    (∀ j, ordinary = some j → (∀ l, l ∉ range R.extension.oldNode → l ≤ i) →
      ∃ c : ℝ, ∀ (u : Space R.extension.ordinaryCount) (z : Space R.extension.scaleCount),
        R.extension.flag.backgroundValue i (Fin.append u z) = c+u j) ∧
    ((ordinary = none ∨ ∃ l, l ∉ range R.extension.oldNode ∧ i < l) →
      ∀ (u : Space R.extension.ordinaryCount) (z : Space R.extension.scaleCount),
        R.extension.flag.backgroundValue i (Fin.append u z) = 0)

private theorem linear_sum {n : ℕ} (f : Space n →L[ℝ] ℝ) (x : Space n) :
    ∑ i, f (Pi.single i 1) * x i = f x := by
  have eq : ∑ i : Fin n, x i • (Pi.single i 1 : Space n) = x := by
    classical
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne; simp [Pi.single_eq_of_ne ne.symm]
    · simp
  calc
    ∑ i, f (Pi.single i 1) * x i = ∑ i, f (x i • (Pi.single i 1 : Space n)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [← map_sum,eq]

/-- The selected numerical plan for a completed reference uses one
additional independent degree in total. The only possible bounded
addition is centered and passive. -/
theorem selected_chain_realization (B : Segment X I V) (δ : NumericalWidth)
    (clock : ℕ → ℕ) (hclock : StrictMono clock) :
    ∃ (R : FloorPlan I) (v : ℕ → ℕ), StrictMono v ∧ R.extension.subsequence = clock ∘ v ∧
      R.Realizes B δ ∧ R.OneResidual ∧
      (∀ a, R.value a = δ.value (B.clock (R.extension.subsequence a))) ∧
      Rows R.extension (fun _ _ => True) ∧ Nonempty (ChainShape R) := by
  classical
  let O := restrictFlag (packetOrdinaryFlag I.field.core I.anchors) clock hclock
  let δ' := alongFloor δ (B.clock ∘ clock) (B.clock_strict.comp hclock)
  obtain ⟨chain⟩ := FloorPromotion.raw_chain_floor O δ' (I.anchors.flag_saturated.reindex clock hclock)
  let Q := chain.raw
  let E := Q.extension
  let L := E.ordinaryCount - I.n
  have card : I.n ≤ E.ordinaryCount := by
    simpa using Fintype.card_le_of_injective E.retainedOrdinary E.retainedOrdinary.injective
  obtain ⟨π₀,keep,_⟩ := positions_permutation (x := L)
    (⟨Fin.elim0,fun i => Fin.elim0 i⟩ : Fin 0 ↪ Fin E.ordinaryCount) E.retainedOrdinary
    (fun i => Fin.elim0 i) (by change L+0+I.n = E.ordinaryCount; omega)
  let π : Fin (L+I.n) ≃ Fin E.ordinaryCount := π₀
  have keep' (i : Fin I.n) : π (Fin.natAdd L i) = E.retainedOrdinary i := keep i
  let shift (j : Fin E.ordinaryCount) : ℝ :=
    if j ∈ range E.retainedOrdinary then 0 else E.flag.ordinaryLimit j
  let ord (a : ℕ) (j : Fin (L+I.n)) := E.flag.ordinary a (π j) - shift (π j)
  let limit (j : Fin (L+I.n)) := E.flag.ordinaryLimit (π j) - shift (π j)
  let retained : Fin I.n ↪ Fin (L+I.n) := ⟨Fin.natAdd L,by intro i j h; apply Fin.ext; simpa using congrArg Fin.val h⟩
  have ordKeep (a : ℕ) (i : Fin I.n) : ord a (retained i) = O.ordinary (E.subsequence a) i := by
    change E.flag.ordinary a (π (Fin.natAdd L i)) - shift (π (Fin.natAdd L i)) = _
    rw [keep', E.retained_values]
    simp [shift]
  have center (j : Fin (L+I.n)) (fresh : j ∉ range retained) : limit j = 0 := by
    have notRetained : π j ∉ range E.retainedOrdinary := by
      rintro ⟨i,eq⟩
      apply fresh
      exact ⟨i,π.injective ((keep' i).trans eq)⟩
    simp only [limit,shift,if_neg notRetained,sub_self]
  have prefFresh (j : Fin E.ordinaryCount) (hj : j ∉ range E.retainedOrdinary) :
      (π.symm j).val < L := by
    by_contra! hlarge
    let l : Fin I.n := ⟨(π.symm j).val-L,by have := (π.symm j).isLt; omega⟩
    have e : Fin.natAdd L l = π.symm j := Fin.ext (by change L+((π.symm j).val-L) = _; omega)
    exact hj ⟨l,(keep' l).symm.trans ((congrArg π e).trans (π.apply_symm_apply j))⟩
  let isLast (i : Fin E.scaleCount) := ∃ j, chain.ordinary = some j ∧
    ∀ l, l ∉ range E.oldNode → l ≤ i
  let rowLinear (i : Fin E.scaleCount) : Space E.ordinaryCount →L[ℝ] ℝ :=
    if h : isLast i then ContinuousLinearMap.proj h.choose else 0
  have rowZero (i : Fin E.scaleCount) (x : Space E.ordinaryCount)
      (hx : ∀ j, j ∉ range E.retainedOrdinary → x j = 0) : rowLinear i x = 0 := by
    by_cases h : isLast i
    · rw [show rowLinear i = ContinuousLinearMap.proj h.choose from dite_eq_left h]
      exact hx h.choose (chain.background.2.1 _ h.choose_spec.1)
    · rw [show rowLinear i = 0 from dite_eq_right h]
      rfl
  have noLast (i : Fin E.scaleCount) (h : ¬ isLast i) :
      chain.ordinary = none ∨ ∃ l, l ∉ range E.oldNode ∧ i < l := by
    cases eq : chain.ordinary with
    | none => exact Or.inl rfl
    | some j =>
      apply Or.inr
      by_contra no
      exact h ⟨j,eq,fun l fresh => le_of_not_gt (fun lt => no ⟨l,fresh,lt⟩)⟩
  have rowVal (i : Fin E.scaleCount) (fresh : i ∉ range E.oldNode) (dep : i ∉ range E.signature.freeNode) :
      ∀ a, E.flag.sequence.background a i = rowLinear i (E.flag.ordinary a) := by
    intro a
    by_cases h : isLast i
    · rw [show rowLinear i = ContinuousLinearMap.proj h.choose from dite_eq_left h]
      exact (chain.background.2.2 i fresh dep).1 _ h.choose_spec.1 h.choose_spec.2 a
    · rw [show rowLinear i = 0 from dite_eq_right h]
      exact (chain.background.2.2 i fresh dep).2 (noLast i h) a

  let χ := coordinateSelector (𝕜 := ℝ) π.symm
  let ι : Space L →L[ℝ] Space (L+I.n) := ContinuousLinearMap.pi
    (Fin.addCases (fun j => ContinuousLinearMap.proj j) (fun _ => 0))
  let prefOrd := coordinateSelector (𝕜 := ℝ) (Fin.castAdd I.n : Fin L → Fin (L+I.n))
  have ιApply (y : Space L) : ι y = Fin.append y 0 := by
    funext j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;> simp [ι]
  let f (i : Fin E.scaleCount) (y : Space L) := rowLinear i shift + rowLinear i (χ (ι y))
  have fan (i : Fin E.scaleCount) (y : Space L) : AnalyticAt ℝ (f i) y := by
    exact analyticAt_const.add ((rowLinear i).analyticAt _ |>.comp ((χ.analyticAt _).comp (ι.analyticAt _)))
  have rowEq (a : ℕ) (i : Fin E.scaleCount) (fresh : i ∉ range E.oldNode) (dep : i ∉ range E.signature.freeNode) :
      E.flag.sequence.background a i = f i (prefOrd (ord a)) := by
    have vanish : rowLinear i (E.flag.ordinary a - shift - χ (ι (prefOrd (ord a)))) = 0 := by
      apply rowZero i
      intro j hj
      have hsmall := prefFresh j hj
      let l : Fin L := ⟨(π.symm j).val,hsmall⟩
      have eq : Fin.castAdd I.n l = π.symm j := Fin.ext rfl
      have pairEq : χ (ι (prefOrd (ord a))) j = ord a (π.symm j) := by
        change ι (prefOrd (ord a)) (π.symm j) = _
        rw [← eq,ιApply,Fin.append_left]
        rfl
      rw [Pi.sub_apply,Pi.sub_apply,pairEq]
      change E.flag.ordinary a j-shift j-(E.flag.ordinary a (π (π.symm j))-shift (π (π.symm j))) = 0
      rw [π.apply_symm_apply,sub_self]
    rw [map_sub,map_sub] at vanish
    rw [rowVal i fresh dep a]
    change rowLinear i (E.flag.ordinary a) =
      rowLinear i shift + rowLinear i (χ (ι (prefOrd (ord a))))
    linarith
  let proj := coordinatePullback retained E.oldNode
  let pref := coordinateSelector (𝕜 := ℝ) (fun j : Fin L => Fin.castAdd E.scaleCount (Fin.castAdd I.n j))
  have projEq (a : ℕ) : proj (Fin.append (ord a) (E.flag.sequence.scale a)) =
      Fin.append (O.ordinary (E.subsequence a)) (O.sequence.scale (E.subsequence a)) := by
    rw [show proj = coordinatePullback retained E.oldNode from rfl,coordinatePullback_append]
    congr 1
    · exact funext (ordKeep a)
    · exact funext (E.old_scale a)
  have prefEq (x : Space (L+I.n)) (z : Space E.scaleCount) : pref (Fin.append x z) = prefOrd x :=
    funext fun j => Fin.append_left _ _ _
  let G : OrdinaryFlag E.signature (L+I.n) := {
    sequence := E.flag.sequence
    ordinary := ord
    ordinaryLimit := limit
    ordinary_converges := by
      apply tendsto_pi_nhds.mpr
      intro j
      exact (tendsto_pi_nhds.mp E.flag.ordinary_converges (π j)).sub tendsto_const_nhds
    chart := proj ⁻¹' O.chart
    chart_open := O.chart_open.preimage proj.continuous
    selected_inside := by intro a; change proj _ ∈ O.chart; rw [projEq]; exact O.selected_inside _
    backgroundValue := fun i x => if h : i ∈ range E.oldNode then O.backgroundValue h.choose (proj x) else f i (pref x)
    background_analytic := by
      intro i x hx
      split
      · exact (O.background_analytic _ (proj x) hx).comp (proj.analyticAt x)
      · exact (fan i _).comp (pref.analyticAt x)
    background_identity := by
      intro a i dep
      split
      · rename_i h
        have oldDep : h.choose ∉ range I.F.freeNode := by
          rintro ⟨j,eq⟩
          apply dep
          exact ⟨Q.free j,by rw [← Q.preserves,eq,h.choose_spec]⟩
        rw [projEq,← O.background_identity _ _ oldDep]
        exact (congrArg (E.flag.sequence.background a) h.choose_spec.symm).trans (E.old_background a _ oldDep)
      · rename_i fresh
        rw [prefEq]
        exact rowEq a i fresh dep }
  let S : FlagSaturation O := {
    scaleCount := E.scaleCount
    freeCount := E.freeCount
    ordinaryCount := L+I.n
    signature := E.signature
    flag := G
    subsequence := E.subsequence
    strictMono := E.strictMono
    oldNode := E.oldNode
    old_scale := E.old_scale
    old_dependent := E.old_dependent
    old_background := E.old_background
    old_coefficient := E.old_coefficient
    no_new_old_terms := E.no_new_old_terms
    saturated := Q.saturated
    retainedOrdinary := retained
    retained_values := ordKeep }
  have bg (i : Fin S.scaleCount) (fresh : i ∉ range S.oldNode) (x : Space (L+I.n)) (z : Space S.scaleCount) :
      S.flag.backgroundValue i (Fin.append x z) = f i (prefOrd x) := by
    change (if h : i ∈ range E.oldNode then O.backgroundValue h.choose (proj (Fin.append x z)) else f i (pref (Fin.append x z))) = _
    rw [dite_eq_right fresh,prefEq]
  have ordBg : S.OrdinaryAddedBackgrounds := by
    refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
    intro i hi hj
    refine ⟨f i ∘ prefOrd,fun x _ => (fan i _).comp (prefOrd.analyticAt x),?_⟩
    intro y _ _
    have e : y = Fin.append (fun j => y (Fin.castAdd E.scaleCount j)) (fun j => y (Fin.natAdd (L+I.n) j)) := Fin.append_castAdd_natAdd.symm
    nth_rw 1 [e]
    exact bg i hi _ _
  let lin := Q.residual.comp χ
  let coeff (j : Fin (L+I.n)) := lin (Pi.single j 1)
  let c := Q.constant + Q.residual shift
  have count : S.ordinaryCount-I.n = L := by change L+I.n-I.n=L; omega
  let R : FloorPlan I := {
    extension := overOriginal S
    free := Q.free
    preserves := Q.preserves
    ordinary := ordBg
    retained := fun i => by change L+i.val = S.ordinaryCount-I.n+i.val; rw [count]
    centered := center
    exponent := Q.exponent
    strict := Q.strict
    remainder := some (c,coeff) }
  have log (a : ℕ) : R.logSize a = -Real.log (δ.value (B.clock (R.extension.subsequence a))) := by
    have recovered := Q.recovery a
    change δ.value (B.clock (clock (E.subsequence a))) = Real.exp
      (-(∑ j, Q.exponent j * E.flag.sequence.scale a j) -
      (Q.residual (E.flag.ordinary a) + Q.constant)) at recovered
    have linEq : lin (ord a) = Q.residual (E.flag.ordinary a) - Q.residual shift := by
      change Q.residual (χ (ord a)) = _
      have e : χ (ord a) = E.flag.ordinary a - shift := by
        funext j
        change E.flag.ordinary a (π (π.symm j))-shift (π (π.symm j)) = _
        rw [π.apply_symm_apply,Pi.sub_apply]
      rw [e,map_sub]
    change c + (∑ j, lin (Pi.single j 1) * ord a j) + (∑ j, Q.exponent j * E.flag.sequence.scale a j) =
      -Real.log (δ.value (B.clock (clock (E.subsequence a))))
    rw [recovered,Real.log_exp,linear_sum lin (ord a),linEq]
    dsimp [c]
    ring
  refine ⟨R,E.subsequence,E.strictMono,rfl,R.realizes_of_expansion B δ (Eventually.of_forall log),?_,fun a => ?_,?_,?_⟩
  · change L+I.n+E.freeCount = I.n+I.k+1
    have eq := Q.balance
    change E.ordinaryCount+E.freeCount = _ at eq
    omega
  · rw [R.value_logSize,log,neg_neg,Real.exp_log (δ.positive _)]
  · intro i hi hj
    let castPrefix := coordinateSelector (𝕜 := ℝ) (Fin.cast count.symm : Fin L → Fin (S.ordinaryCount-I.n))
    refine ⟨f i ∘ castPrefix,(fan i _).comp (castPrefix.analyticAt _),Eventually.of_forall fun x z _ => ?_,trivial⟩
    exact bg i hi x z

  · let ordinary := chain.ordinary.map π.symm
    have ordinaryEq (j : Fin (L+I.n)) (hj : ordinary = some j) : chain.ordinary = some (π j) := by
      cases eq : chain.ordinary with
      | none => simp [ordinary,eq] at hj
      | some a =>
        have e : π.symm a = j := by simpa [ordinary,eq] using hj
        rw [← e,π.apply_symm_apply]
    have ordinaryFresh (j : Fin (L+I.n)) (hj : ordinary = some j) : j ∉ range retained := by
      rintro ⟨l,rfl⟩
      exact chain.background.2.1 _ (ordinaryEq _ hj) ⟨l,(keep' l).symm⟩
    refine ⟨⟨chain.last,ordinary,chain.graph,?_,ordinaryFresh,?_,?_⟩⟩
    · have h : ordinary = none ↔ chain.ordinary = none := by cases eq : chain.ordinary <;> simp [ordinary,eq]
      exact chain.background.1.trans (not_congr h).symm
    · rcases chain.scalar with ⟨all,j,hj,project⟩ | ⟨first,fresh,unit,order,zero⟩
      · refine Or.inl ⟨all,π.symm j,c,by simp [ordinary,hj] <;> rfl,?_⟩
        change some (c,coeff) = some (c,Pi.single (π.symm j) 1)
        congr 2
        funext l
        change Q.residual (χ (Pi.single l 1)) = _
        rw [project]
        change (Pi.single l 1 : Space (L+I.n)) (π.symm j) = _
        by_cases e : l = π.symm j
        · subst l; simp
        · simp [Pi.single_eq_of_ne e,Pi.single_eq_of_ne (Ne.symm e)]
      · refine Or.inr ⟨first,fresh,unit,order,?_⟩
        have cz : c = 0 := by change Q.constant + Q.residual shift = 0; rw [chain.constant,zero]; simp
        have coeffz : coeff = 0 := by
          funext j
          change Q.residual (χ (Pi.single j 1)) = 0
          rw [zero]
          rfl
        change some (c,coeff) = some (0,0)
        rw [cz,coeffz]
    · intro i fresh dep
      constructor
      · intro j hj biggest
        change Fin (L+I.n) at j
        change Fin E.scaleCount at i
        have h : isLast i := ⟨π j,ordinaryEq j hj,biggest⟩
        have same : h.choose = π j := Option.some.inj (h.choose_spec.1.symm.trans (ordinaryEq j hj))
        refine ⟨shift (π j),fun u z => ?_⟩
        rw [show R.extension.flag.backgroundValue i (Fin.append u z) = f i (prefOrd u) from bg i fresh u z]
        change rowLinear i shift + rowLinear i (χ (ι (prefOrd u))) = _
        rw [show rowLinear i = ContinuousLinearMap.proj h.choose from dite_eq_left h,same]
        change shift (π j) + ι (prefOrd u) (π.symm (π j)) = shift (π j)+u j
        rw [π.symm_apply_apply,ιApply]
        have hsmall : j.val < L := by
          simpa only [π.symm_apply_apply] using prefFresh (π j) (chain.background.2.1 _ (ordinaryEq j hj))
        let t : Fin L := ⟨j.val,hsmall⟩
        have eq : Fin.castAdd I.n t = j := Fin.ext rfl
        change Space (L+I.n) at u
        have read : Fin.append (prefOrd u) (0 : Space I.n) j = u j := by
          rw [← eq,Fin.append_left]
          rfl
        rw [read]
      · intro h u z
        change ordinary = none ∨ ∃ l : Fin E.scaleCount, l ∉ range E.oldNode ∧ i < l at h
        have notLast : ¬ isLast i := by
          rintro ⟨j,hj,biggest⟩
          rcases h with none | ⟨l,hl,lt⟩
          · have e : ordinary = some (π.symm j) := by simp [ordinary,hj] <;> rfl
            exact Option.some_ne_none _ (e.symm.trans none)
          · exact (not_lt_of_ge (biggest l hl)) lt
        rw [show R.extension.flag.backgroundValue i (Fin.append u z) = f i (prefOrd u) from bg i fresh u z]
        change rowLinear i shift + rowLinear i (χ (ι (prefOrd u))) = 0
        rw [show rowLinear i = 0 from dite_eq_right notLast]
        simp

#print axioms selected_chain_realization

end Hilbert16.CleanRoom.FloorPlan
