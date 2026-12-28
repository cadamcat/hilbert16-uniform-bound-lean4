import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorIncrement
import Hilbert16.CleanRoom.Tools.RetestTaylorInsertedRates
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.CleanRoom.Tools.RetestTaylorRowsPerm
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained triangular rate recursion with actual Taylor cutoffs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial.TaylorSeries
open Classical Hilbert16.Blueprint
variable {m d : ℕ}

theorem prune_flatMap (live : Fin m → Space d → Prop) {α : Type}
    (xs : List α) (f : α → TaylorSeries m d) :
    prune live (xs.flatMap f) = xs.flatMap (fun x => prune live (f x)) := by
  unfold prune
  rw [List.filter_flatMap]

theorem PermBelow.append {M : ℝ} {X X' Y Y' : TaylorSeries m d}
    (hX : PermBelow M X X') (hY : PermBelow M Y Y') : PermBelow M (X++Y) (X'++Y') := by
  unfold PermBelow truncate at *
  rw [List.filter_append,List.filter_append]
  exact hX.append hY

end Hilbert16.ExponentialMonomial.TaylorSeries

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial
open TaylorSeries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}

private theorem flatMap_attach_value {α β : Type} (xs : List α) (f : α → List β) :
    xs.attach.flatMap (fun a => f a.1) = xs.flatMap f := by
  unfold List.flatMap
  rw [List.attach_map_val]

theorem retainedTaylor_flatMap {d e : ℕ} (he : e ≤ D.m) {α : Type} (xs : List α) (f : α → TaylorSeries E.m d) :
    p.retainedTaylor he (xs.flatMap f) = xs.flatMap (fun a => p.retainedTaylor he (f a)) := by
  unfold retainedTaylor
  rw [List.map_flatMap]

/-- The selected finite band-rate recursion retains the full collection
of live Taylor terms below any common cutoff covered on both sides. -/
theorem rateDifference_retained (i : Fin E.m) (sign : Bool)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (K K' M₀ M₁ M : ℝ) (oldK : M ≤ K) (newK : M ≤ K') (oldM : M ≤ M₀) (newM : M ≤ M₁)
    (l : Fin E.m) :
    PermBelow M
      (p.retainedTaylor (p.node i).isLt (prune (BackgroundPrefixLive C sign (i.val+1) i.isLt)
        (BandExpansion.rateDifference E.F (coreChildren C sign i.val i.isLt K) M₀ l)))
      (prune (BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt)
        (BandExpansion.rateDifference D.F (coreChildren C' sign (p.node i).val (p.node i).isLt K') M₁ (p.node l))) := by
  let live := BackgroundPrefixLive C sign (i.val+1) i.isLt
  let live' := BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt
  let children := coreChildren C sign i.val i.isLt K
  let children' := coreChildren C' sign (p.node i).val (p.node i).isLt K'
  change PermBelow M (p.retainedTaylor (p.node i).isLt (prune live (BandExpansion.rateDifference E.F children M₀ l)))
    (prune live' (BandExpansion.rateDifference D.F children' M₁ (p.node l)))
  induction h : E.m-l.val using Nat.strong_induction_on generalizing l with
  | _ s ih =>
    rw [BandExpansion.rateDifference,BandExpansion.rateDifference]
    by_cases free : l ∈ range E.F.freeNode
    · have keptFree : p.node l ∈ range D.F.freeNode := by
        obtain ⟨r,rfl⟩ := free
        exact ⟨p.free r,(p.freeNode r).symm⟩
      rw [if_pos free,if_pos keptFree]
      exact List.Perm.refl _
    · rw [if_neg free,if_neg (p.dependent l free)]
      let row (q : Fin E.m) := if l < q then smul (E.F.coefficient l q : ℂ)
        (BandExpansion.rateDifference E.F children M₀ q) else []
      let row' (q : Fin D.m) := if p.node l < q then smul (D.F.coefficient (p.node l) q : ℂ)
        (BandExpansion.rateDifference D.F children' M₁ q) else []
      let U := (List.finRange E.m).flatMap row ++ BandExpansion.backgroundIncrement children l
      let V := (List.finRange D.m).flatMap row' ++ BandExpansion.backgroundIncrement children' (p.node l)
      have permRows : PermBelow M
          (p.retainedTaylor (p.node i).isLt (prune live ((List.finRange E.m).flatMap row)))
          (prune live' ((List.finRange D.m).flatMap row')) := by
        rw [prune_flatMap,prune_flatMap,p.retainedTaylor_flatMap]
        apply PermBelow.flatMap_retained p.node.toEmbedding _ _ (List.nodup_finRange _) (List.nodup_finRange _)
          List.mem_finRange List.mem_finRange
        · intro q
          change PermBelow M (p.retainedTaylor (p.node i).isLt (prune live (row q))) (prune live' (row' (p.node q)))
          by_cases lt : l < q
          · have lt' : p.node l < p.node q := p.node.lt_iff_lt.mpr lt
            simp only [row,row',if_pos lt,if_pos lt',p.coefficients l free q]
            by_cases z : (E.F.coefficient l q : ℂ) = 0
            · rw [z,prune_smul_zero,prune_smul_zero]; exact List.Perm.refl _
            · rw [prune_smul _ _ _ z,prune_smul _ _ _ z,p.retainedTaylor_smul]
              have smaller : E.m-q.val < s := by rw [← h]; have := q.isLt; omega
              exact (ih _ smaller q rfl).smul _
          · simp only [row,row',if_neg lt,if_neg (mt p.node.lt_iff_lt.mp lt)]
            exact List.Perm.refl _
        · intro q fresh
          by_cases lt : p.node l < q
          · simp only [row',if_pos lt,p.unused l free q fresh,Complex.ofReal_zero,prune_smul_zero,truncate]; rfl
          · simp only [row',if_neg lt]; rfl
      have inner : PermBelow M (p.retainedTaylor (p.node i).isLt (prune live U)) (prune live' V) := by
        unfold U V
        rw [prune_append,prune_append,p.retainedTaylor_append]
        exact permRows.append (p.backgroundIncrement_retained i l sign (retained l free) K K' M oldK newK)
      have posU : Positive U := by
        apply positive_append _ (BandExpansion.backgroundIncrement_positive children l)
        apply positive_flatMap
        intro q _
        unfold row
        split_ifs
        · exact positive_smul _ (BandExpansion.rateDifference_positive E.F children M₀ q)
        · exact positive_nil
      have posV : Positive V := by
        apply positive_append _ (BandExpansion.backgroundIncrement_positive children' (p.node l))
        apply positive_flatMap
        intro q _
        unfold row'
        split_ifs
        · exact positive_smul _ (BandExpansion.rateDifference_positive D.F children' M₁ q)
        · exact positive_nil
      have readU : ((List.finRange E.m).attach.flatMap (fun q => row q.1)) ++
          BandExpansion.backgroundIncrement children l = U := by rw [flatMap_attach_value]
      have readV : ((List.finRange D.m).attach.flatMap (fun q => row' q.1)) ++
          BandExpansion.backgroundIncrement children' (p.node l) = V := by rw [flatMap_attach_value]
      change PermBelow M (p.retainedTaylor (p.node i).isLt (prune live
        (mulTrunc M₀ [(0,BandExpansion.dependentScale E.F l)] (expSubOne M₀
          (((List.finRange E.m).attach.flatMap (fun q => row q.1)) ++ BandExpansion.backgroundIncrement children l)))))
        (prune live' (mulTrunc M₁ [(0,BandExpansion.dependentScale D.F (p.node l))]
          (expSubOne M₁ (((List.finRange D.m).attach.flatMap (fun q => row' q.1)) ++
            BandExpansion.backgroundIncrement children' (p.node l)))))
      rw [readU,readV,prune_mulTrunc,prune_mulTrunc,prune_expSubOne live M₀ U posU,
        prune_expSubOne live' M₁ V posV,p.retainedTaylor_mulTrunc,p.retainedTaylor_expSubOne]
      have unitU : prune live [(0,BandExpansion.dependentScale E.F l)] = [(0,BandExpansion.dependentScale E.F l)] := by
        simp [prune,TaylorTerm.Dead,BandExpansion.dependentScale]
      have unitV : prune live' [(0,BandExpansion.dependentScale D.F (p.node l))] = [(0,BandExpansion.dependentScale D.F (p.node l))] := by
        simp [prune,TaylorTerm.Dead,BandExpansion.dependentScale]
      rw [unitU,unitV]
      have base : p.retainedTaylor (p.node i).isLt [(0,BandExpansion.dependentScale E.F (d := i.val) l)] = [(0,BandExpansion.dependentScale D.F (p.node l))] := by
        simp only [retainedTaylor,List.map_singleton,p.retainedTerm_dependentScale (p.node i).isLt l free]
      rw [base]
      apply PermBelow.mulTrunc oldM newM
      · intro a ha; rw [List.mem_singleton] at ha; subst a; exact le_rfl
      · intro a ha; rw [List.mem_singleton] at ha; subst a; exact le_rfl
      · intro a ha
        exact (positive_expSubOne M₀ (p.retainedTaylor_positive (p.node i).isLt (prune_positive live posU)) a ha).le
      · intro a ha
        exact (positive_expSubOne M₁ (prune_positive live' posV) a ha).le
      · exact List.Perm.refl _
      · exact inner.expSubOne oldM newM (p.retainedTaylor_positive _ (prune_positive live posU)) (prune_positive live' posV)

#print axioms rateDifference_retained

end Hilbert16.CleanRoom.Retention
