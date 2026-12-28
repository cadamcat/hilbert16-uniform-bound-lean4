import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentMonomialPrefixes
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorIncrement
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorInsertedRates
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient displayed monomial coefficient comparison -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial
open TaylorSeries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}

/-- At a newly inserted band, the retained current scale differences
have no live Taylor terms. The dependent row ignores every inserted
node, and its retained later rows have the same vanishing increment. -/
theorem independentRateDifference_inserted_nil (j : Fin D.m) (fresh : j ∉ range p.node) (sign : Bool)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (K M : ℝ) (l : Fin E.m) :
    prune (BackgroundPrefixLive C' sign (j.val+1) j.isLt)
      (BandExpansion.rateDifference D.F (coreChildren C' sign j.val j.isLt K) M (p.node l)) = [] := by
  let live := BackgroundPrefixLive C' sign (j.val+1) j.isLt
  let children := coreChildren C' sign j.val j.isLt K
  change prune live (BandExpansion.rateDifference D.F children M (p.node l)) = []
  induction h : E.m-l.val using Nat.strong_induction_on generalizing l with
  | _ s ih =>
    rw [BandExpansion.rateDifference]
    split_ifs with free
    · rfl
    · have dep : l ∉ range E.F.freeNode := by
        rintro ⟨r,rfl⟩
        exact free ⟨p.free r,(p.freeNode r).symm⟩
      let rows := (List.finRange D.m).attach.flatMap (fun q =>
        if _h : p.node l < q.1 then
          smul (D.F.coefficient (p.node l) q.1 : ℂ) (BandExpansion.rateDifference D.F children M q.1)
        else [])
      have emptyRows : prune live rows = [] := by
        apply prune_flatMap_nil
        intro q _
        split_ifs with later
        · by_cases kept : q.1 ∈ range p.node
          · obtain ⟨r,hr⟩ := kept
            have laterOld : l < r := p.node.lt_iff_lt.mp (by rwa [hr])
            have smaller : E.m-r.val < s := by rw [← h]; have := r.isLt; omega
            rw [← hr]
            exact prune_smul_nil live (ih _ smaller r rfl) _
          · rw [p.unused l dep q.1 kept,Complex.ofReal_zero]
            exact prune_smul_zero live _
        · rfl
      have emptyIncrement := p.independentBackgroundIncrement_inserted_nil (π := π) (base := base) j fresh l sign (retained l dep) K
      have positiveRows : Positive rows := by
        apply positive_flatMap
        intro q _
        split_ifs
        · exact positive_smul _ (BandExpansion.rateDifference_positive D.F children M _)
        · exact positive_nil
      have positive := positive_append positiveRows (BandExpansion.backgroundIncrement_positive children (p.node l))
      change prune live (mulTrunc M [(0,BandExpansion.dependentScale D.F (p.node l))]
        (expSubOne M (rows ++ BandExpansion.backgroundIncrement children (p.node l)))) = []
      rw [prune_mulTrunc,prune_expSubOne live M _ positive,prune_append,emptyRows,emptyIncrement,
        List.nil_append,expSubOne_nil,mulTrunc,mul_nil_right]
      rfl


#print axioms independentRateDifference_inserted_nil

end Hilbert16.CleanRoom.Retention
