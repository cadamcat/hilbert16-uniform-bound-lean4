import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The inserted zero prefixes of the displayed monomial tree -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial
open Hilbert16.Blueprint

/-- Extend a finite exponent prefix by zero on the remaining nodes. -/
def prefixExtend {m d : ℕ} (α : Space d) : Space m :=
  fun j => if h : j.val < d then α ⟨j.val,h⟩ else 0

theorem prefixOf_extend {m d : ℕ} (hd : d ≤ m) (α : Space d) :
    prefixOf (prefixExtend (m := m) α) d hd = α := by
  funext j
  change (if h : j.val < d then α ⟨j.val,h⟩ else 0) = α j
  rw [dif_pos j.isLt]

end Hilbert16.ExponentialMonomial

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- The selected prefix with inserted zero coordinates; all earlier
retained values are read from the given original prefix. -/
def retainedPrefix {d e : ℕ} (he : e ≤ D.m) (α : Space d) : Space e :=
  prefixOf (extendScaleCoefficient p.node (prefixExtend (m := E.m) α)) e he

/-- On a retained next node, extending a prefix by the owning exponent
commutes with insertion. -/
theorem retainedPrefix_snoc (i : Fin E.m) (α : Space i.val) (a : ℝ) :
    p.retainedPrefix (p.node i).isLt (Fin.snoc α a) =
      Fin.snoc (p.retainedPrefix (p.node i).isLt.le α) a := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    change extendScaleCoefficient p.node (prefixExtend (m := E.m) (Fin.snoc α a)) (p.node i) = a
    rw [extendScaleCoefficient_old]
    simp only [prefixExtend,dif_pos (Nat.lt_succ_self _)]
    exact Fin.snoc_last _ _
  | cast j =>
    rw [Fin.snoc_castSucc]
    let q : Fin D.m := ⟨j.val,lt_trans j.isLt (p.node i).isLt⟩
    change extendScaleCoefficient p.node (prefixExtend (m := E.m) (Fin.snoc α a)) q =
      extendScaleCoefficient p.node (prefixExtend (m := E.m) α) q
    by_cases kept : q ∈ range p.node
    · obtain ⟨l,hl⟩ := kept
      have lt : l.val < i.val := p.node.lt_iff_lt.mp (by rw [hl]; exact j.isLt)
      rw [← hl]
      rw [extendScaleCoefficient_old,extendScaleCoefficient_old]
      simp only [prefixExtend,dif_pos lt,dif_pos (lt_trans lt (Nat.lt_succ_self _))]
      exact Fin.snoc_castSucc _ _ ⟨l.val,lt⟩
    · rw [extendScaleCoefficient_new _ _ _ kept,extendScaleCoefficient_new _ _ _ kept]

/-- An inserted next node contributes a zero exponent to the retained
prefix of the same original depth. -/
theorem retainedPrefix_inserted {d : ℕ} (j : Fin D.m) (fresh : j ∉ range p.node) (α : Space d) :
    p.retainedPrefix j.isLt α = Fin.snoc (p.retainedPrefix j.isLt.le α) 0 := by
  funext q
  induction q using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    change extendScaleCoefficient p.node (prefixExtend (m := E.m) α) j = 0
    exact extendScaleCoefficient_new _ _ _ fresh
  | cast q =>
    rw [Fin.snoc_castSucc]
    rfl

/-- Semantic background support agrees for the actual retained
prefixes, including syntactic children whose terminal coefficient is
zero. -/
theorem backgroundPrefixLive_prefix {C : PacketCore E.Tag E.F E.n E.b}
    {C' : PacketCore D.Tag D.F D.n D.b} (l : Fin E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    {d e : ℕ} (hd : d ≤ E.m) (he : e ≤ D.m)
    (aligned : ∀ q : Fin E.m, q.val < d ↔ (p.node q).val < e) (α : Space d) :
    BackgroundPrefixLive C' sign e he (p.node l) (p.retainedPrefix he α) ↔
      BackgroundPrefixLive C sign d hd l α := by
  simpa only [retainedPrefix,prefixOf_extend] using
    p.backgroundPrefixLive_retained l sign retained (prefixExtend α) d e hd he aligned

/-- A nonzero value in an inserted coordinate of a background prefix
forces every terminal coefficient of that prefix to vanish. -/
theorem backgroundPrefixLive_inserted_zero {C : PacketCore E.Tag E.F E.n E.b}
    {C' : PacketCore D.Tag D.F D.n D.b} (l : Fin E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    {d : ℕ} (hd : d ≤ D.m) (α : Space d) (j : Fin d)
    (fresh : (⟨j.val,lt_of_lt_of_le j.isLt hd⟩ : Fin D.m) ∉ range p.node)
    (live : BackgroundPrefixLive C' sign d hd (p.node l) α) : α j = 0 := by
  obtain ⟨ν,eq,nonzero⟩ := live
  have kept : exponentOfCoordinates D.m ν ∈ range (raiseExponent p.node) := by
    by_contra absent
    have read := congrArg (fun z => z.coeff (exponentOfCoordinates D.m ν)) retained
    rw [p.reindexSeries_new _ absent] at read
    exact nonzero read
  obtain ⟨μ,hm⟩ := kept
  have coords := congrArg (exponentCoordinates D.m) hm
  rw [raiseExponent,exponentCoordinates_ofCoordinates,exponentCoordinates_ofCoordinates] at coords
  rw [← eq]
  change ν ⟨j.val,lt_of_lt_of_le j.isLt hd⟩ = 0
  rw [← coords,extendScaleCoefficient_new _ _ _ fresh]

#print axioms retainedPrefix_snoc
#print axioms backgroundPrefixLive_prefix
#print axioms backgroundPrefixLive_inserted_zero

end Hilbert16.CleanRoom.Retention
