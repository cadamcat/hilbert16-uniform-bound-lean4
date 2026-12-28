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
import Hilbert16.CleanRoom.Tools.RetestCurrentAnalyticSeries
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The nonvanishing original background subtrees of a displayed monomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (sign : Bool)

/-- A background prefix is supported when at least one of its full
terminal coefficients is a nonzero ordinary germ. This may be strictly
smaller than the syntactic background tree. -/
def BackgroundPrefixLive (d : ℕ) (hd : d ≤ m) (l : Fin m) (α : Space d) : Prop :=
  ∃ ν : Space m, prefixOf ν d hd = α ∧
    ((C.backgroundAtlas l).tree.array sign).coeff (exponentOfCoordinates m ν) ≠ 0

/-- A semantic child has a semantic parent. -/
theorem BackgroundPrefixLive.init {d : ℕ} {hd : d+1 ≤ m} {l : Fin m} {α : Space (d+1)}
    (live : BackgroundPrefixLive C sign (d+1) hd l α) :
    BackgroundPrefixLive C sign d (Nat.le_of_succ_le hd) l (Fin.init α) := by
  obtain ⟨ν,eq,nonzero⟩ := live
  exact ⟨ν,(prefixOf_init ν d hd).symm.trans (congrArg Fin.init eq),nonzero⟩

/-- Every semantic child belongs to the actual raw child set. -/
theorem BackgroundPrefixLive.mem_children {d : ℕ} {hd : d+1 ≤ m} {l : Fin m} {α : Space (d+1)}
    (live : BackgroundPrefixLive C sign (d+1) hd l α) :
    α (Fin.last d) ∈ (C.backgroundAtlas l).tree.children sign ⟨d,hd⟩ (Fin.init α) := by
  obtain ⟨ν,eq,nonzero⟩ := live
  rw [← eq,prefixOf_init,prefixOf_last]
  change ν ⟨d,hd⟩ ∈ (C.backgroundAtlas l).tree.children sign ⟨d,hd⟩ (PacketLabel.takePrefix ν ⟨d,hd⟩)
  by_contra absent
  exact nonzero ((C.backgroundAtlas l).tree.absent_leaf sign ν ⟨d,hd⟩ absent)

/-- At the terminal depth a semantic background prefix is exactly its
actual nonzero ordinary germ. -/
theorem backgroundPrefixLive_full (l : Fin m) (ν : Space m) :
    BackgroundPrefixLive C sign m le_rfl l ν ↔
      ((C.backgroundAtlas l).tree.array sign).coeff (exponentOfCoordinates m ν) ≠ 0 := by
  constructor
  · rintro ⟨μ,eq,nonzero⟩
    rw [prefixOf_full] at eq
    rwa [← eq]
  · intro hn
    exact ⟨ν,prefixOf_full ν,hn⟩

end Hilbert16.ExponentialMonomial

namespace Hilbert16.CleanRoom.Retention
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences
open private current_germPullback_injective from Hilbert16.CleanRoom.Tools.RetestCurrentAnalyticSeries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}

/-- The retained ordinary projection is surjective, so it cannot turn
a nonzero analytic germ into zero. -/
theorem coefficientPullback_injective : Function.Injective p.coefficientPullback := by
  intro x y heq
  apply Subtype.ext
  apply current_germPullback_injective p
  exact congrArg Subtype.val heq

/-- At aligned chronological bands the supported background prefixes
are exactly the old prefixes with zeros at inserted coordinates. -/
theorem backgroundPrefixLive_retained (l : Fin E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (ν : Space E.m) (d e : ℕ) (hd : d ≤ E.m) (he : e ≤ D.m)
    (aligned : ∀ q : Fin E.m, q.val < d ↔ (p.node q).val < e) :
    BackgroundPrefixLive C' sign e he (p.node l) (prefixOf (extendScaleCoefficient p.node ν) e he) ↔
      BackgroundPrefixLive C sign d hd l (prefixOf ν d hd) := by
  classical
  have pref (x y : Space E.m) : prefixOf (extendScaleCoefficient p.node x) e he =
      prefixOf (extendScaleCoefficient p.node y) e he ↔ prefixOf x d hd = prefixOf y d hd := by
    constructor
    · intro same
      funext j
      let q : Fin E.m := ⟨j.val,lt_of_lt_of_le j.isLt hd⟩
      let j' : Fin e := ⟨(p.node q).val,(aligned q).mp j.isLt⟩
      have read := congrFun same j'
      change extendScaleCoefficient p.node x (p.node q) = extendScaleCoefficient p.node y (p.node q) at read
      rw [extendScaleCoefficient_old,extendScaleCoefficient_old] at read
      exact read
    · intro same
      funext j
      let q : Fin D.m := ⟨j.val,lt_of_lt_of_le j.isLt he⟩
      change extendScaleCoefficient p.node x q = extendScaleCoefficient p.node y q
      by_cases kept : q ∈ range p.node
      · obtain ⟨r,eq⟩ := kept
        rw [← eq,extendScaleCoefficient_old,extendScaleCoefficient_old]
        exact congrFun same ⟨r.val,(aligned r).mpr (by rw [eq]; exact j.isLt)⟩
      · rw [extendScaleCoefficient_new _ _ _ kept,extendScaleCoefficient_new _ _ _ kept]
  constructor
  · rintro ⟨μ,eq,nonzero⟩
    have kept : exponentOfCoordinates D.m μ ∈ range (raiseExponent p.node) := by
      by_contra absent
      have read := congrArg (fun z => z.coeff (exponentOfCoordinates D.m μ)) retained
      rw [p.reindexSeries_new _ absent] at read
      exact nonzero read
    obtain ⟨ω,hw⟩ := kept
    let x := exponentCoordinates E.m ω
    have coords : extendScaleCoefficient p.node x = μ := by
      have h := congrArg (exponentCoordinates D.m) hw
      simpa only [raiseExponent,exponentCoordinates_ofCoordinates] using h
    have read := congrArg (fun z => z.coeff (raiseExponent p.node ω)) retained
    rw [p.reindexSeries_retained,hw] at read
    change ((C'.backgroundAtlas (p.node l)).tree.array sign).coeff (exponentOfCoordinates D.m μ) =
      p.coefficientPullback (((C.backgroundAtlas l).tree.array sign).coeff ω) at read
    refine ⟨x,(pref x ν).mp (by rwa [coords]),?_⟩
    intro hz
    change ((C.backgroundAtlas l).tree.array sign).coeff (exponentOfCoordinates E.m (exponentCoordinates E.m ω)) = 0 at hz
    rw [exponentOfCoordinates_coordinates] at hz
    exact nonzero (read.trans (by rw [hz,map_zero]))
  · rintro ⟨μ,eq,nonzero⟩
    refine ⟨extendScaleCoefficient p.node μ,(pref μ ν).mpr eq,?_⟩
    have read := congrArg (fun z => z.coeff (raiseExponent p.node (exponentOfCoordinates E.m μ))) retained
    rw [p.reindexSeries_retained,raiseExponent,exponentCoordinates_ofCoordinates] at read
    change ((C'.backgroundAtlas (p.node l)).tree.array sign).coeff
      (exponentOfCoordinates D.m (extendScaleCoefficient p.node μ)) = _ at read
    rw [read]
    intro hz
    apply nonzero
    exact p.coefficientPullback_injective (hz.trans (map_zero p.coefficientPullback).symm)

#print axioms coefficientPullback_injective
#print axioms backgroundPrefixLive_retained

end Hilbert16.CleanRoom.Retention
