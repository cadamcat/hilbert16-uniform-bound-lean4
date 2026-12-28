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
import Hilbert16.CleanRoom.Tools.RetestTaylorChildLists
import Hilbert16.CleanRoom.Tools.RetestTaylorDependentFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorEarlierRates
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite aligned prefix induction on the actual displayed monomial tree -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial
open Set Classical Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)

/-- The selected finite terms of a label with zero-weight terms removed. -/
def liveLabelTerms (d : ℕ) (hd : d ≤ m) (α : Space d) : List (TaylorTerm m d) :=
  (labelTerms C γ sign d hd α).filter (fun τ => decide (¬ TaylorTerm.Dead (BackgroundPrefixLive C sign d hd) τ))

theorem liveLabelTerms_succ (d : ℕ) (hd : d+1 ≤ m) (α : Space (d+1)) :
    liveLabelTerms C γ sign (d+1) hd α =
      liveChildTerms C sign hd (α (Fin.last d)) (liveLabelTerms C γ sign d (Nat.le_of_succ_le hd) (Fin.init α)) := by
  unfold liveLabelTerms
  rw [labelTerms_succ,liveChildTerms_eq,liveChildTerms_prune]

theorem liveLabelTerms_dependent (d : ℕ) (hd : d ≤ m) (α : Space d) :
    ∀ τ ∈ liveLabelTerms C γ sign d hd α, TaylorTerm.DependentFactors F τ :=
  fun τ h => labelTerms_dependentFactors F C γ sign d hd α τ (List.mem_of_mem_filter h)

theorem liveLabelTerms_live (d : ℕ) (hd : d ≤ m) (α : Space d) :
    ∀ τ ∈ liveLabelTerms C γ sign d hd α, ¬ TaylorTerm.Dead (BackgroundPrefixLive C sign d hd) τ := by
  intro τ h
  exact of_decide_eq_true (List.mem_filter.mp h).2

theorem liveLabelTerms_earlier (d : ℕ) (hd : d ≤ m) (α : Space d) :
    ∀ τ ∈ liveLabelTerms C γ sign d hd α, TaylorTerm.EarlierRatesZero d τ :=
  fun τ h => labelTerms_earlierRatesZero C γ sign d hd α τ (List.mem_of_mem_filter h)

theorem liveChildTerms_perm {d : ℕ} (hd : d < m) (a : ℝ) {X Y : List (TaylorTerm m d)}
    (h : X.Perm Y) : (liveChildTerms C sign hd a X).Perm (liveChildTerms C sign hd a Y) :=
  h.flatMap_right _

end Hilbert16.ExponentialMonomial

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}

/-- For every new prefix depth there is an aligned old prefix depth,
obtained by counting precisely the retained nodes already extracted. -/
theorem exists_alignedPrefix (e : ℕ) (he : e ≤ D.m) :
    ∃ d ≤ E.m, ∀ q : Fin E.m, q.val < d ↔ (p.node q).val < e := by
  induction e with
  | zero => exact ⟨0,Nat.zero_le _,fun _ => by simp⟩
  | succ e ih =>
    let j : Fin D.m := ⟨e,he⟩
    by_cases kept : j ∈ range p.node
    · obtain ⟨i,hi⟩ := kept
      have eq : (p.node i).val = e := congrArg Fin.val hi
      refine ⟨i.val+1,i.isLt,fun q => ?_⟩
      rw [← eq,Nat.lt_succ_iff,Nat.lt_succ_iff]
      exact p.node.le_iff_le.symm
    · obtain ⟨d,hd,align⟩ := ih (Nat.le_of_succ_le he)
      refine ⟨d,hd,fun q => ?_⟩
      rw [align q]
      have ne : (p.node q).val ≠ e := fun eq => kept ⟨q,Fin.ext eq⟩
      omega

/-- On aligned prefixes, the entire literal live collection of the new
Taylor terms is the retained old collection, by finite induction along
the actual new node list. -/
theorem liveLabelTerms_retained (γ ν : Space E.m) (sign : Bool)
    (background : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    ∀ (e : ℕ) (he : e ≤ D.m) (d : ℕ) (hd : d ≤ E.m)
      (aligned : ∀ q : Fin E.m, q.val < d ↔ (p.node q).val < e),
      ((liveLabelTerms C γ sign d hd (prefixOf ν d hd)).map (p.retainedTerm he)).Perm
        (liveLabelTerms C' (extendScaleCoefficient p.node γ) sign e he
          (prefixOf (extendScaleCoefficient p.node ν) e he)) := by
  let γ' := extendScaleCoefficient p.node γ
  let ν' := extendScaleCoefficient p.node ν
  intro e
  induction e with
  | zero =>
    intro he d hd aligned
    have dzero : d = 0 := by
      by_contra h
      let q : Fin E.m := ⟨0,by omega⟩
      exact (Nat.not_lt_zero _) ((aligned q).mp (by change 0 < d; omega))
    subst d
    have left : liveLabelTerms C γ sign 0 hd (prefixOf ν 0 hd) = [TaylorTerm.monomial γ] := by
      simp [liveLabelTerms,labelTerms,TaylorTerm.monomial,TaylorTerm.Dead]
    have right : liveLabelTerms C' γ' sign 0 he (prefixOf ν' 0 he) = [TaylorTerm.monomial γ'] := by
      simp [liveLabelTerms,labelTerms,TaylorTerm.monomial,TaylorTerm.Dead]
    rw [left,right,List.map_singleton,p.retainedTerm_monomial]
  | succ e ih =>
    intro he d hd aligned
    let j : Fin D.m := ⟨e,he⟩
    by_cases kept : j ∈ range p.node
    · obtain ⟨i,hi⟩ := kept
      have eEq : (p.node i).val = e := congrArg Fin.val hi
      have iLt : i.val < d := (aligned i).mpr (by omega)
      have dLe : d ≤ i.val+1 := by
        by_contra hn
        let q : Fin E.m := ⟨i.val+1,by omega⟩
        have greater : i < q := Nat.lt_succ_self _
        have newGreater : (p.node i).val < (p.node q).val := p.node.strictMono greater
        have newBefore := (aligned q).mp (by change i.val+1 < d; omega)
        omega
      have dEq : d = i.val+1 := by omega
      subst d
      subst e
      have align0 (q : Fin E.m) : q.val < i.val ↔ (p.node q).val < (p.node i).val := p.node.lt_iff_lt.symm
      have prev := ih (p.node i).isLt.le i.val i.isLt.le align0
      rw [liveLabelTerms_succ,liveLabelTerms_succ,prefixOf_init,prefixOf_last,prefixOf_init,prefixOf_last]
      rw [extendScaleCoefficient_old]
      let U := liveLabelTerms C γ sign i.val i.isLt.le (prefixOf ν i.val i.isLt.le)
      let V := liveLabelTerms C' γ' sign (p.node i).val (p.node i).isLt.le (prefixOf ν' (p.node i).val (p.node i).isLt.le)
      have step := p.liveChildTerms_retained (C := C) (C' := C') i sign (ν i) U
        (liveLabelTerms_dependent C γ sign i.val i.isLt.le _) (liveLabelTerms_live C γ sign i.val i.isLt.le _) background
      exact step.trans (liveChildTerms_perm C' sign (p.node i).isLt (ν i) prev)
    · have align0 (q : Fin E.m) : q.val < d ↔ (p.node q).val < e := by
        rw [aligned q]
        have ne : (p.node q).val ≠ e := fun eq => kept ⟨q,Fin.ext eq⟩
        omega
      have prev := ih (Nat.le_of_succ_le he) d hd align0
      rw [liveLabelTerms_succ,prefixOf_init,prefixOf_last]
      have zero : extendScaleCoefficient p.node ν j = 0 := extendScaleCoefficient_new _ _ _ kept
      change List.Perm _ (liveChildTerms C' sign he (extendScaleCoefficient p.node ν j)
        (liveLabelTerms C' γ' sign e (Nat.le_of_succ_le he) (prefixOf ν' e (Nat.le_of_succ_le he))))
      rw [zero]
      let U := liveLabelTerms C γ sign d hd (prefixOf ν d hd)
      have step := p.liveChildTerms_inserted (C := C) (C' := C') hd j kept align0 sign 0 U
        (liveLabelTerms_dependent C γ sign d hd _) (liveLabelTerms_live C γ sign d hd _)
        (liveLabelTerms_earlier C γ sign d hd _) background
      rw [if_pos rfl] at step
      exact ((List.Perm.of_eq step.symm)).trans (liveChildTerms_perm C' sign he 0 prev)

#print axioms exists_alignedPrefix
#print axioms liveLabelTerms_retained

end Hilbert16.CleanRoom.Retention
