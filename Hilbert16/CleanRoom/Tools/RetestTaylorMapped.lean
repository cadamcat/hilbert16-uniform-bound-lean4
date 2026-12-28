import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestMonomialPrefixes
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveSeedOccurrence
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.FlagSequences.ExponentTransport
/-! # The finite Taylor operations under insertion of zero exponent coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D) {d e : ℕ} (he : e ≤ D.m)

/-- The list of actual terms retains multiplicity and extraction exponent. -/
def retainedTaylor (X : TaylorSeries E.m d) : TaylorSeries D.m e :=
  X.map fun a => (a.1,p.retainedTerm he a.2)

theorem retainedTerm_one : p.retainedTerm he (TaylorTerm.one : TaylorTerm E.m d) = TaylorTerm.one := by
  unfold retainedTerm TaylorTerm.one
  congr 1
  · funext j
    by_cases kept : j ∈ range p.node
    · obtain ⟨q,rfl⟩ := kept
      exact p.retainedPowers_old 0 q
    · exact p.retainedPowers_new 0 kept
  · funext j
    by_cases kept : j ∈ range p.node
    · obtain ⟨q,rfl⟩ := kept
      exact extendScaleCoefficient_old _ _ _
    · exact extendScaleCoefficient_new _ _ _ kept

theorem retainedTaylor_one : p.retainedTaylor he (TaylorSeries.one : TaylorSeries E.m d) = TaylorSeries.one := by
  simp [retainedTaylor,TaylorSeries.one,p.retainedTerm_one he]

theorem retainedTaylor_append (X Y : TaylorSeries E.m d) :
    p.retainedTaylor he (X++Y) = p.retainedTaylor he X ++ p.retainedTaylor he Y := List.map_append

theorem retainedTaylor_mul (X Y : TaylorSeries E.m d) :
    p.retainedTaylor he (TaylorSeries.mul X Y) = TaylorSeries.mul (p.retainedTaylor he X) (p.retainedTaylor he Y) := by
  unfold retainedTaylor TaylorSeries.mul
  rw [List.map_flatMap,List.flatMap_map]
  apply congrArg (fun f => X.flatMap f)
  funext a
  simp only [List.map_map,Function.comp_def,p.retainedTerm_mul]

theorem retainedTaylor_smul (c : ℂ) (X : TaylorSeries E.m d) :
    p.retainedTaylor he (TaylorSeries.smul c X) = TaylorSeries.smul c (p.retainedTaylor he X) := by
  simp only [retainedTaylor,TaylorSeries.smul,List.map_map,Function.comp_def,p.retainedTerm_smul]

theorem retainedTaylor_truncate (M : ℝ) (X : TaylorSeries E.m d) :
    p.retainedTaylor he (TaylorSeries.truncate M X) = TaylorSeries.truncate M (p.retainedTaylor he X) := by
  unfold retainedTaylor TaylorSeries.truncate
  rw [List.filter_map]
  rfl

theorem retainedTaylor_mulTrunc (M : ℝ) (X Y : TaylorSeries E.m d) :
    p.retainedTaylor he (TaylorSeries.mulTrunc M X Y) =
      TaylorSeries.mulTrunc M (p.retainedTaylor he X) (p.retainedTaylor he Y) := by
  rw [TaylorSeries.mulTrunc,p.retainedTaylor_truncate,p.retainedTaylor_mul]
  rfl

theorem retainedTaylor_powTrunc (M : ℝ) (X : TaylorSeries E.m d) (j : ℕ) :
    p.retainedTaylor he (TaylorSeries.powTrunc M X j) = TaylorSeries.powTrunc M (p.retainedTaylor he X) j := by
  induction j with
  | zero => exact p.retainedTaylor_one he
  | succ j ih => rw [TaylorSeries.powTrunc,TaylorSeries.powTrunc,p.retainedTaylor_mulTrunc,ih]

theorem retainedTaylor_minExponent (X : TaylorSeries E.m d) :
    TaylorSeries.minExponent (p.retainedTaylor he X) = TaylorSeries.minExponent X := by
  unfold retainedTaylor TaylorSeries.minExponent
  rw [List.map_map]
  rfl

theorem retainedTaylor_expSubOne (M : ℝ) (X : TaylorSeries E.m d) :
    p.retainedTaylor he (TaylorSeries.expSubOne M X) = TaylorSeries.expSubOne M (p.retainedTaylor he X) := by
  unfold TaylorSeries.expSubOne TaylorSeries.taylorDegree
  rw [p.retainedTaylor_minExponent]
  change ((List.range _).flatMap _).map _ = _
  rw [List.map_flatMap]
  apply congrArg (fun f => (List.range (Nat.ceil (M / TaylorSeries.minExponent X)+1)).flatMap f)
  funext j
  change p.retainedTaylor he (TaylorSeries.smul _ (TaylorSeries.powTrunc M X (j+1))) = _
  rw [p.retainedTaylor_smul,p.retainedTaylor_powTrunc]

theorem retainedTaylor_expTrunc (M : ℝ) (X : TaylorSeries E.m d) :
    p.retainedTaylor he (TaylorSeries.expTrunc M X) = TaylorSeries.expTrunc M (p.retainedTaylor he X) := by
  unfold TaylorSeries.expTrunc
  rw [p.retainedTaylor_append,p.retainedTaylor_one,p.retainedTaylor_expSubOne]

theorem retainedTaylor_lower {M : ℝ} {X : TaylorSeries E.m d} (h : TaylorSeries.LowerBound M X) :
    TaylorSeries.LowerBound M (p.retainedTaylor he X) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact h x hx

theorem retainedTaylor_positive {X : TaylorSeries E.m d} (h : TaylorSeries.Positive X) :
    TaylorSeries.Positive (p.retainedTaylor he X) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact h x hx

#print axioms retainedTaylor_mul
#print axioms retainedTaylor_expTrunc

end Hilbert16.CleanRoom.Retention
