import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentMonomialPrefixes
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorChildLists
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorLabels
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorLeafGerm
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
import Hilbert16.CleanRoom.Tools.RetestMonomialFull
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorChildLists
import Hilbert16.CleanRoom.Tools.RetestTaylorLabels
import Hilbert16.CleanRoom.Tools.RetestTaylorLeafGerm
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient displayed monomial coefficient comparison -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}

/-- A nonzero newly inserted exponent extinguishes every live term in
that child and every later descendant of the actual Taylor tree. -/
theorem independentLiveLabelTerms_outside
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (γ : Space E.m) (μ : Space D.m) (sign : Bool)
    (background : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    ∀ (e : ℕ) (he : e ≤ D.m), (∃ j : Fin D.m, j.val < e ∧ j ∉ range p.node ∧ μ j ≠ 0) →
      liveLabelTerms C' (extendScaleCoefficient p.node γ) sign e he (prefixOf μ e he) = [] := by
  let ν : Space E.m := fun q => μ (p.node q)
  let γ' := extendScaleCoefficient p.node γ
  intro e
  induction e with
  | zero => rintro he ⟨j,hj,_,_⟩; omega
  | succ e ih =>
    intro he outside
    by_cases earlier : ∃ j : Fin D.m, j.val < e ∧ j ∉ range p.node ∧ μ j ≠ 0
    · rw [liveLabelTerms_succ,prefixOf_init,prefixOf_last,ih (Nat.le_of_succ_le he) earlier]
      rfl
    · let j : Fin D.m := ⟨e,he⟩
      have fresh : j ∉ range p.node := by
        obtain ⟨l,lt,fr,nz⟩ := outside
        have eq : l = j := Fin.ext (by
          change l.val < e+1 at lt
          have notEarlier : ¬ l.val < e := fun h => earlier ⟨l,h,fr,nz⟩
          change l.val = e
          omega)
        exact eq ▸ fr
      have nonzero : μ j ≠ 0 := by
        obtain ⟨l,lt,fr,nz⟩ := outside
        have eq : l = j := Fin.ext (by
          have notEarlier : ¬ l.val < e := fun h => earlier ⟨l,h,fr,nz⟩
          change l.val = e
          omega)
        exact eq ▸ nz
      have prefixEq : prefixOf μ e (Nat.le_of_succ_le he) = prefixOf (extendScaleCoefficient p.node ν) e (Nat.le_of_succ_le he) := by
        funext q
        let r : Fin D.m := ⟨q.val,lt_of_lt_of_le q.isLt (Nat.le_of_succ_le he)⟩
        change μ r = extendScaleCoefficient p.node ν r
        by_cases kept : r ∈ range p.node
        · obtain ⟨l,hl⟩ := kept
          rw [← hl,extendScaleCoefficient_old]
        · rw [extendScaleCoefficient_new _ _ _ kept]
          by_contra hn
          exact earlier ⟨r,q.isLt,kept,hn⟩
      obtain ⟨d,hd,aligned⟩ := p.exists_alignedPrefix e (Nat.le_of_succ_le he)
      let U := liveLabelTerms C γ sign d hd (prefixOf ν d hd)
      have alignedPrefix : (U.map (p.retainedTerm j.isLt.le)).Perm (liveLabelTerms C' γ' sign e (Nat.le_of_succ_le he) (prefixOf μ e (Nat.le_of_succ_le he))) := by
        rw [prefixEq]
        exact p.independentLiveLabelTerms_retained (π := π) (base := base) (injective := injective) γ ν sign background e (Nat.le_of_succ_le he) d hd aligned
      have step := p.independentLiveChildTerms_inserted (π := π) (base := base) (injective := injective) hd j fresh aligned sign (μ j) U
        (liveLabelTerms_dependent C γ sign d hd _) (liveLabelTerms_live C γ sign d hd _)
        (liveLabelTerms_earlier C γ sign d hd _) background
      rw [if_neg nonzero] at step
      rw [liveLabelTerms_succ,prefixOf_init,prefixOf_last]
      have perm := liveChildTerms_perm C' sign j.isLt (μ j) alignedPrefix.symm
      apply List.perm_nil.mp
      exact perm.trans (List.Perm.of_eq step)

/-- Every actual signed terminal coefficient of the displayed monomial
is retained at the inserted exponent with its ordinary germ pulled
back. All exponents outside the insertion image have zero coefficient. -/
theorem independentTaylorTree_retained
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (γ : Space E.m)
    (background : ∀ l ∉ range E.F.freeNode, ∀ sign,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (sign : Bool) :
    ((taylorTree C' (extendScaleCoefficient p.node γ)).array sign).toHahnSeries =
      p.independentReindexSeries π base (((taylorTree C γ).array sign).toHahnSeries) := by
  apply HahnSeries.ext
  funext μ
  by_cases kept : μ ∈ range (raiseExponent p.node)
  · obtain ⟨ν,rfl⟩ := kept
    rw [p.independentReindex_retained π base]
    change leafGerm C' sign (leafTerms C' (extendScaleCoefficient p.node γ) sign
        (exponentCoordinates D.m (raiseExponent p.node ν))) =
      (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (leafGerm C sign (leafTerms C γ sign (exponentCoordinates E.m ν)))
    rw [raiseExponent,exponentCoordinates_ofCoordinates,leafGerm_prune C' sign,leafGerm_prune C sign]
    let x := exponentCoordinates E.m ν
    let U := liveLabelTerms C γ sign E.m le_rfl x
    let V := liveLabelTerms C' (extendScaleCoefficient p.node γ) sign D.m le_rfl (extendScaleCoefficient p.node x)
    change leafGerm C' sign V = (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (leafGerm C sign U)
    have aligned (q : Fin E.m) : q.val < E.m ↔ (p.node q).val < D.m := ⟨fun _ => (p.node q).isLt,fun _ => q.isLt⟩
    have perm := p.independentLiveLabelTerms_retained (π := π) (base := base) (injective := injective) γ x sign (fun l h => background l h sign) D.m le_rfl E.m le_rfl aligned
    rw [prefixOf_full,prefixOf_full] at perm
    rw [← leafGerm_perm C' sign perm]
    exact p.independentLeafGerm_retained (π := π) (base := base) U sign (liveLabelTerms_dependent C γ sign E.m le_rfl x) (fun l h => background l h sign)
  · rw [p.independentReindex_new π base _ kept]
    change leafGerm C' sign (leafTerms C' (extendScaleCoefficient p.node γ) sign (exponentCoordinates D.m μ)) = 0
    rw [leafGerm_prune]
    change leafGerm C' sign (liveLabelTerms C' (extendScaleCoefficient p.node γ) sign D.m le_rfl (exponentCoordinates D.m μ)) = 0
    have outside : ∃ j : Fin D.m, j.val < D.m ∧ j ∉ range p.node ∧ exponentCoordinates D.m μ j ≠ 0 := by
      by_contra h
      apply kept
      apply raiseExponent_of_supported p.node μ
      intro j fresh
      by_contra hn
      exact h ⟨j,j.isLt,fresh,hn⟩
    have empty := p.independentLiveLabelTerms_outside (π := π) (base := base) (injective := injective) γ (exponentCoordinates D.m μ) sign (fun l h => background l h sign) D.m le_rfl outside
    rw [prefixOf_full] at empty
    rw [empty,leafGerm_nil]


#print axioms independentLiveLabelTerms_outside
#print axioms independentTaylorTree_retained

end Hilbert16.CleanRoom.Retention
