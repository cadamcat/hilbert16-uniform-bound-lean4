import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTransition
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixBudget
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixGrowth
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRaw
import Hilbert16.CleanRoom.Calculus.SheetGrowth
import Hilbert16.CleanRoom.Calculus.SourceFinite
import Hilbert16.Retest.PrefixSupport
/-! # The raw growth inventory of a solved coefficient

Use the zero labels for the equations and each finitely admitted
exponent for the scalar, equations and owning symbols. The projected
inventory at a positive depth depends only on the exponent already
selected there.
Source: `04-calculus.tex:59–71,95–127,943–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))
  (clean sign : Bool) (p : Fin (m + 1)) {c : ℝ}

open Classical in
def PrefixBudget.raws (q : ℕ) (hm : 0 < m) (i : PrefixBudget m) : Finset (OldItem m q) :=
  letI := Fintype.ofFinite (Source m q)
  Finset.univ.biUnion fun s => (insert 0 (i.finite hm).toFinset).image fun μ => OldItem.raw s μ

theorem PrefixBudget.raw_mem {hm : 0 < m} {i : PrefixBudget m} {s : Source m q} {ν : FlagExponent m} :
    OldItem.raw s ν ∈ i.raws q hm ↔ ν = 0 ∨ i.Admits ν := by
  classical
  unfold raws
  simp
  grind

theorem PrefixBudget.raw_cases {hm : 0 < m} {i : PrefixBudget m} {o : OldItem m q} (h : o ∈ i.raws q hm) :
    ∃ s ν, o = .raw s ν ∧ (ν = 0 ∨ i.Admits ν) := by
  classical
  obtain ⟨s, _, h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp h
  exact ⟨s, ν, rfl, by simpa using hν⟩

theorem series_growth_inventory (hm : 0 < m) (c0 : 0 < c) :
    ∃ items : ℕ → FlagExponent m → Finset (FlagExponent m),
      ∀ α, seriesValue symbols A clean sign p α ∈ SheetPoint.fixedRing clean symbols A sign p c
        (PrefixBudget.raws q hm (fun r => items r (cut r (ofPrefix p α)))) := by
  let D := fun i : PrefixBudget m => SheetPoint.fixedRing clean symbols A sign p c (i.raws q hm)
  exact PrefixBudget.reexpand symbols A clean sign p D
    (fun a i => Bounded.const (SheetPoint.fixedStages clean c (i.raws q hm)) a)
    (fun r i _ h => Bounded.wirt (SheetPoint.fixedStages clean c (i.raws q hm)) h (unknownCoordinate n k r))
    (fun _ => SheetPoint.fixedRing_reciprocal clean c0 fun _ => PrefixBudget.raw_mem.mpr (Or.inl rfl))
    (fun _ hs _ hν _ admitted => SheetPoint.fixedRing_value clean hs hν
      (PrefixBudget.raw_mem.mpr (Or.inr admitted)))

#print axioms PrefixBudget.raw_mem
#print axioms PrefixBudget.raw_cases
#print axioms series_growth_inventory

end Hilbert16.CleanRoom.Series
