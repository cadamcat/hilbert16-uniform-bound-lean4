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
import Hilbert16.CleanRoom.Tools.RetestIndependentPullbackInjective
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained live background prefixes on independent ambient coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)

/-- At aligned chronological bands the supported background prefixes
are exactly the old prefixes with zeros at inserted coordinates. -/
theorem independentBackgroundPrefixLive_retained
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (l : Fin E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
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
      rw [p.independentReindex_new π base _ absent] at read
      exact nonzero read
    obtain ⟨ω,hw⟩ := kept
    let x := exponentCoordinates E.m ω
    have coords : extendScaleCoefficient p.node x = μ := by
      have h := congrArg (exponentCoordinates D.m) hw
      simpa only [raiseExponent,exponentCoordinates_ofCoordinates] using h
    have read := congrArg (fun z => z.coeff (raiseExponent p.node ω)) retained
    rw [p.independentReindex_retained π base,hw] at read
    change ((C'.backgroundAtlas (p.node l)).tree.array sign).coeff (exponentOfCoordinates D.m μ) =
      (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base) (((C.backgroundAtlas l).tree.array sign).coeff ω) at read
    refine ⟨x,(pref x ν).mp (by rwa [coords]),?_⟩
    intro hz
    change ((C.backgroundAtlas l).tree.array sign).coeff (exponentOfCoordinates E.m (exponentCoordinates E.m ω)) = 0 at hz
    rw [exponentOfCoordinates_coordinates] at hz
    exact nonzero (read.trans (by rw [hz,map_zero]))
  · rintro ⟨μ,eq,nonzero⟩
    refine ⟨extendScaleCoefficient p.node μ,(pref μ ν).mpr eq,?_⟩
    have read := congrArg (fun z => z.coeff (raiseExponent p.node (exponentOfCoordinates E.m μ))) retained
    rw [p.independentReindex_retained π base,raiseExponent,exponentCoordinates_ofCoordinates] at read
    change ((C'.backgroundAtlas (p.node l)).tree.array sign).coeff
      (exponentOfCoordinates D.m (extendScaleCoefficient p.node μ)) = _ at read
    rw [read]
    intro hz
    apply nonzero
    exact injective (hz.trans (map_zero (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)).symm)

#print axioms independentBackgroundPrefixLive_retained

end Hilbert16.CleanRoom.Retention
