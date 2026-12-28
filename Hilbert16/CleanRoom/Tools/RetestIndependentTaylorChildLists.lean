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
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorExpandTerm
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorInsertedExpand
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorChildLists
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorDependentFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorEarlierRates
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient displayed monomial coefficient comparison -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}

/-- Extracting a child at a retained owning band preserves the full
literal live list, transported through the inserted exponent positions. -/
theorem independentLiveChildTerms_retained
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (i : Fin E.m) (sign : Bool) (a : ℝ) (terms : List (TaylorTerm E.m i.val))
    (dep : ∀ τ ∈ terms, TaylorTerm.DependentFactors E.F τ)
    (live : ∀ τ ∈ terms, ¬ TaylorTerm.Dead (BackgroundPrefixLive C sign i.val i.isLt.le) τ)
    (background : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    ((liveChildTerms C sign i.isLt a terms).map (p.retainedTerm (p.node i).isLt)).Perm
      (liveChildTerms C' sign (p.node i).isLt a (terms.map (p.retainedTerm (p.node i).isLt.le))) := by
  unfold liveChildTerms
  rw [List.map_flatMap,List.flatMap_map]
  apply List.Perm.flatMap_left
  intro τ hτ
  have nonzero : τ.coeff ≠ 0 := fun h => live τ hτ (Or.inl h)
  have expanded := p.independentExpandTerm_retained (π := π) (base := base) (injective := injective) (C := C) (C' := C') i sign τ (BandExpansion.childCutoff a) (dep τ hτ) nonzero background
  rw [p.retainedTaylor_coeffAt]
  exact expanded.coeffAt (BandExpansion.lt_childCutoff a)

/-- A new unused band keeps precisely the zero child of each retained
live term. Every nonzero extracted exponent has an empty live list. -/
theorem independentLiveChildTerms_inserted
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) {d : ℕ} (hd : d ≤ E.m) (j : Fin D.m) (fresh : j ∉ range p.node)
    (aligned : ∀ q : Fin E.m, q.val < d ↔ (p.node q).val < j.val) (sign : Bool) (a : ℝ)
    (terms : List (TaylorTerm E.m d)) (dep : ∀ τ ∈ terms, TaylorTerm.DependentFactors E.F τ)
    (live : ∀ τ ∈ terms, ¬ TaylorTerm.Dead (BackgroundPrefixLive C sign d hd) τ)
    (rate : ∀ τ ∈ terms, TaylorTerm.EarlierRatesZero d τ)
    (background : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    liveChildTerms C' sign j.isLt a (terms.map (p.retainedTerm j.isLt.le)) =
      if a = 0 then terms.map (p.retainedTerm j.isLt) else [] := by
  unfold liveChildTerms
  rw [List.flatMap_map]
  have compare (τ : TaylorTerm E.m d) (hτ : τ ∈ terms) :
      TaylorSeries.coeffAt a (TaylorSeries.prune (BackgroundPrefixLive C' sign (j.val+1) j.isLt)
        (BandExpansion.expandTerm D.F (coreChildren C' sign j.val j.isLt
          (BandExpansion.childCutoff a+coreKidShift C' sign j.val j.isLt (p.retainedTerm j.isLt.le τ))) j.isLt
          (BandExpansion.childCutoff a) (p.retainedTerm j.isLt.le τ))) =
      if a = 0 then [p.retainedTerm j.isLt τ] else [] := by
    rw [p.independentInsertedExpandTerm (π := π) (base := base) (injective := injective) hd j fresh aligned sign τ (BandExpansion.childCutoff a) (dep τ hτ) (live τ hτ) (rate τ hτ) background]
    by_cases h : a = 0
    · subst a
      have pos : 0 < BandExpansion.childCutoff 0 := BandExpansion.lt_childCutoff 0
      simp [pos,TaylorSeries.coeffAt]
    · rw [if_neg h]
      split_ifs
      · simp [TaylorSeries.coeffAt,Ne.symm h]
      · rfl
  rw [List.flatMap_congr compare]
  split_ifs with h
  · exact List.flatMap_pure_eq_map _ _
  · simp


#print axioms independentLiveChildTerms_retained
#print axioms independentLiveChildTerms_inserted

end Hilbert16.CleanRoom.Retention
