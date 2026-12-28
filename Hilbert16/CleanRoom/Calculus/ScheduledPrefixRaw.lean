import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.RawAdmissible
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixBudget
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixCollision
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixRing
import Hilbert16.CleanRoom.Calculus.ScheduledPrefixStep
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite prefix inventories of a re-expanded raw function

The equations, the original scalar and the owning symbols all use
the same lists of projected input exponents. The zero-prefix
Jacobian is paid independently of the output exponent.
Source: `04-calculus.tex:245–306,356–402,968–977,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series.PrefixBudget

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))
  (clean sign : Bool) (p : Fin (m + 1))

local notation "At" => sourceAtlas symbols A
local notation "Read" => Readings At sign p
local notation "rules" => openRules symbols A sign p

theorem reexpand (D : PrefixBudget m → Subring Read)
    (scalar : ∀ (c : ℂ) i, (fun _ _ => c : Read) ∈ D i)
    (derivative : ∀ r i x, x ∈ D i → (rules).deriv r x ∈ D i)
    (leading : ∀ i, (fun ρ x => (zeroJacobian symbols A sign p ρ x)⁻¹ : Read) ∈ D i)
    (read : ∀ s, Source.At p.val s → ∀ ν ∈ readLabels symbols A clean sign s p.val,
      ∀ i : PrefixBudget m, i.Admits ν → Reading.value s (prefixOf p ν) ∈ D i) :
    ∃ items : ℕ → FlagExponent m → Finset (FlagExponent m),
      ∀ α, seriesValue symbols A clean sign p α ∈ D (fun r => items r (cut r (ofPrefix p α))) := by
  let T := prefixRing m (atDepth m) D
  have raw (s : Source m q) (hs : Source.At p.val s) :
      rawArray At sign p s (sourceLabels clean s) ∈ T := by
    refine ⟨fun r γ => {i | 0 < r → γ ∈ i r}, includes, fun ν i all => ?_⟩
    by_cases active : ν ∈ readLabels symbols A clean sign s p.val
    · rw [rawArray_of_mem active]
      exact read s hs ν active i all
    · rw [rawArray_of_notMem active]
      exact (D i).zero_mem
  have common (c : ℂ) : CommonInput (atDepth m) D (fun _ _ => c) :=
    ⟨fun _ => univ, fun _ => univ_mem, fun i _ => scalar c i⟩
  have symbol (j : Fin m) (l : Fin q) : (rules).symbol j l ∈ T :=
    openRules_symbol_mem symbols A sign p T (fun c => prefixRing_const (common c))
      (fun j i im hj => raw (.symbol j i im) hj) j l
  let inverse : Read := fun ρ x => (zeroJacobian symbols A sign p ρ x)⁻¹
  have inputs : PrefixInputs rules inverse 0 (atDepth m) D := by
    refine ⟨scalar, derivative, ?_, openRules_first _ _ _ _, ?_,
      ⟨fun _ => univ, fun _ => univ_mem, fun i _ => leading i⟩⟩
    · intro j _ r
      obtain ⟨E, hE, x⟩ := symbol j r
      exact ⟨E, hE, fun ν _ => x ν⟩
    · intro r
      obtain ⟨E, hE, x⟩ := raw (.equation r) trivial
      exact ⟨E, hE, fun ν _ => x ν⟩
  obtain ⟨items, paid⟩ := run inputs (raw .main trivial) p.val (Nat.le_of_lt_succ p.isLt)
  exact ⟨items, fun α => paid (ofPrefix p α)⟩

#print axioms reexpand

end Hilbert16.CleanRoom.Series.PrefixBudget
