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
import Hilbert16.CleanRoom.Tools.RetestTaylorDependentFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorEarlierRates
import Hilbert16.CleanRoom.Tools.RetestTaylorExpandTerm
import Hilbert16.CleanRoom.Tools.RetestTaylorInsertedExpand
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained collections of terms at each actual Taylor child label -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial.TaylorSeries
open Classical Hilbert16.Blueprint
variable {m d : ℕ}

theorem coeffAt_prune (live : Fin m → Space d → Prop) (a : ℝ) (X : TaylorSeries m d) :
    (coeffAt a X).filter (fun t => decide (¬ TaylorTerm.Dead live t)) = coeffAt a (prune live X) := by
  unfold coeffAt prune
  rw [List.filter_map,List.filter_filter,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p _
  simp [Function.comp_def,Bool.and_comm]

theorem PermBelow.coeffAt {M a : ℝ} {X Y : TaylorSeries m d} (h : PermBelow M X Y) (below : a < M) :
    (coeffAt a X).Perm (coeffAt a Y) := by
  unfold PermBelow at h
  rw [← coeffAt_truncate below X,← coeffAt_truncate below Y]
  unfold TaylorSeries.coeffAt
  exact (h.filter _).map _

end Hilbert16.ExponentialMonomial.TaylorSeries

namespace Hilbert16.ExponentialMonomial
open Classical Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (sign : Bool)

/-- The selected next coefficient, with semantic zero terminal factors
removed but all of its literal live term multiplicities retained. -/
def liveChildTerms {d : ℕ} (hd : d < m) (a : ℝ) (terms : List (TaylorTerm m d)) : List (TaylorTerm m (d+1)) :=
  terms.flatMap fun τ => TaylorSeries.coeffAt a (TaylorSeries.prune (BackgroundPrefixLive C sign (d+1) hd)
    (BandExpansion.expandTerm F (coreChildren C sign d hd (BandExpansion.childCutoff a + coreKidShift C sign d hd τ))
      hd (BandExpansion.childCutoff a) τ))

theorem liveChildTerms_eq {d : ℕ} (hd : d < m) (a : ℝ) (terms : List (TaylorTerm m d)) :
    (BandExpansion.childTerms F (fun M => coreChildren C sign d hd M) (coreKidShift C sign d hd) hd a terms).filter
      (fun τ => decide (¬ TaylorTerm.Dead (BackgroundPrefixLive C sign (d+1) hd) τ)) =
      liveChildTerms C sign hd a terms := by
  unfold BandExpansion.childTerms liveChildTerms
  rw [List.filter_flatMap]
  apply congrArg (fun f => terms.flatMap f)
  funext τ
  exact TaylorSeries.coeffAt_prune _ _ _

/-- The live child list depends only on the live incoming term list. -/
theorem liveChildTerms_prune {d : ℕ} (hd : d < m) (a : ℝ) (terms : List (TaylorTerm m d)) :
    liveChildTerms C sign hd a terms = liveChildTerms C sign hd a
      (terms.filter (fun τ => decide (¬ TaylorTerm.Dead (BackgroundPrefixLive C sign d hd.le) τ))) := by
  rw [← liveChildTerms_eq,← liveChildTerms_eq]
  exact childTerms_prune C sign hd a terms

end Hilbert16.ExponentialMonomial

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}

/-- Retention of a full finite series commutes with the selected
coefficient's literal list of terms. -/
theorem retainedTaylor_coeffAt {d e : ℕ} (he : e ≤ D.m) (a : ℝ) (X : TaylorSeries E.m d) :
    (TaylorSeries.coeffAt a X).map (p.retainedTerm he) = TaylorSeries.coeffAt a (p.retainedTaylor he X) := by
  unfold retainedTaylor TaylorSeries.coeffAt
  rw [List.filter_map,List.map_map,List.map_map]
  rfl

/-- Extracting a child at a retained owning band preserves the full
literal live list, transported through the inserted exponent positions. -/
theorem liveChildTerms_retained (i : Fin E.m) (sign : Bool) (a : ℝ) (terms : List (TaylorTerm E.m i.val))
    (dep : ∀ τ ∈ terms, TaylorTerm.DependentFactors E.F τ)
    (live : ∀ τ ∈ terms, ¬ TaylorTerm.Dead (BackgroundPrefixLive C sign i.val i.isLt.le) τ)
    (background : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    ((liveChildTerms C sign i.isLt a terms).map (p.retainedTerm (p.node i).isLt)).Perm
      (liveChildTerms C' sign (p.node i).isLt a (terms.map (p.retainedTerm (p.node i).isLt.le))) := by
  unfold liveChildTerms
  rw [List.map_flatMap,List.flatMap_map]
  apply List.Perm.flatMap_left
  intro τ hτ
  have nonzero : τ.coeff ≠ 0 := fun h => live τ hτ (Or.inl h)
  have expanded := p.expandTerm_retained (C := C) (C' := C') i sign τ (BandExpansion.childCutoff a) (dep τ hτ) nonzero background
  rw [p.retainedTaylor_coeffAt]
  exact expanded.coeffAt (BandExpansion.lt_childCutoff a)

/-- A new unused band keeps precisely the zero child of each retained
live term. Every nonzero extracted exponent has an empty live list. -/
theorem liveChildTerms_inserted {d : ℕ} (hd : d ≤ E.m) (j : Fin D.m) (fresh : j ∉ range p.node)
    (aligned : ∀ q : Fin E.m, q.val < d ↔ (p.node q).val < j.val) (sign : Bool) (a : ℝ)
    (terms : List (TaylorTerm E.m d)) (dep : ∀ τ ∈ terms, TaylorTerm.DependentFactors E.F τ)
    (live : ∀ τ ∈ terms, ¬ TaylorTerm.Dead (BackgroundPrefixLive C sign d hd) τ)
    (rate : ∀ τ ∈ terms, TaylorTerm.EarlierRatesZero d τ)
    (background : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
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
    rw [p.insertedExpandTerm hd j fresh aligned sign τ (BandExpansion.childCutoff a) (dep τ hτ) (live τ hτ) (rate τ hτ) background]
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

#print axioms liveChildTerms_retained
#print axioms liveChildTerms_inserted

end Hilbert16.CleanRoom.Retention
