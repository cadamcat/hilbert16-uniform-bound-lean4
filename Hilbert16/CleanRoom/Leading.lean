import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Leading normalization commutes with retesting a chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.FlagSequences

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
  {i : Fin (E.d + 1)}

/-- The order of normalization is the first nonzero paired
exponent of the actual slot. Source: `05-elimination.tex:687–705`. -/
def Endpoint.firstExponent (Z : Endpoint source) (i : Fin (Z.d + 1))
    (h : ¬ (Z.slots i).core.tree.array.IsZero) : Retest.FlagExponent Z.m :=
  (first_paired_exponent (Z.slots i).core h).choose

def Endpoint.division (Z : Endpoint source) (i : Fin (Z.d + 1))
    (h : ¬ (Z.slots i).core.tree.array.IsZero) : PacketFormula (Z.d + 1) Z.n Z.m Z.k :=
  .mul (.base i) (.monomial (-exponentCoordinates Z.m (Z.firstExponent i h)))

namespace Retention

namespace arrays

/-- A coefficient at a retained exponent vanishes exactly when its
old germ vanishes. Source: `04-calculus.tex:1107–1137`. -/
theorem zero (h : p.arrays i) (sign : Bool) (ν : Retest.FlagExponent E.m) :
    ((D.slots (p.slot i)).core.tree.array sign).coeff (raiseExponent p.node ν) = 0 ↔
      ((E.slots i).core.tree.array sign).coeff ν = 0 := by
  have eq := h.1 sign (exponentCoordinates E.m ν)
  simp only [exponentOfCoordinates_coordinates] at eq
  have germ := selector_germ_zero_iff p.ordinary p.base
    (((E.slots i).core.tree.array sign).coeff ν : Germ (𝓝 E.b) ℂ)
  rw [← eq] at germ
  constructor
  · intro hn
    exact Subtype.ext (germ.mp (congrArg Subtype.val hn))
  · intro ho
    exact Subtype.ext (germ.mpr (congrArg Subtype.val ho))

theorem nonzero (h : p.arrays i) (hn : ¬ (E.slots i).core.tree.array.IsZero) :
    ¬ (D.slots (p.slot i)).core.tree.array.IsZero :=
  fun hz => hn fun sign ν => (h.zero sign ν).mp (hz sign _)

theorem supported (h : p.arrays i) (sign : Bool) (μ : Retest.FlagExponent D.m)
    (ne : ((D.slots (p.slot i)).core.tree.array sign).coeff μ ≠ 0) :
    ∃ ν, raiseExponent p.node ν = μ := by
  apply raiseExponent_of_supported
  intro j hj
  by_contra active
  have eq := h.2 sign (exponentCoordinates D.m μ) j hj active
  rw [exponentOfCoordinates_coordinates] at eq
  exact ne eq

/-- The selected first paired exponent, including a zero exponent,
is the zero extension of the earlier one. Source:
`04-calculus.tex:1107–1137`, `05-elimination.tex:687–705`. -/
theorem first (h : p.arrays i) (hn : ¬ (E.slots i).core.tree.array.IsZero)
    (hn' : ¬ (D.slots (p.slot i)).core.tree.array.IsZero) :
    D.firstExponent (p.slot i) hn' = raiseExponent p.node (E.firstExponent i hn) := by
  let μ := E.firstExponent i hn
  let ν := D.firstExponent (p.slot i) hn'
  have old : FirstPairedExponent (E.slots i).core μ := (first_paired_exponent _ hn).choose_spec
  have new : FirstPairedExponent (D.slots (p.slot i)).core ν := (first_paired_exponent _ hn').choose_spec
  change ν = raiseExponent p.node μ
  apply le_antisymm
  · by_contra! earlier
    obtain ⟨sign, ne⟩ := old.1
    exact ne ((h.zero sign μ).mp (new.2 sign _ earlier))
  · obtain ⟨sign, ne⟩ := new.1
    obtain ⟨δ, eq⟩ := h.supported sign ν ne
    rw [← eq]
    apply (raiseExponent_strictMono _).monotone
    by_contra! earlier
    have hz := (h.zero sign δ).mpr (old.2 sign δ earlier)
    rw [eq] at hz
    exact ne hz

end arrays

/-- The normalized expression uses the same exponents on the
retained nodes and has the same value wherever it is retested.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:687–705`. -/
def Leading (p : Retention E D) : Prop :=
  ∀ (i : Fin (E.d + 1)) (h : ¬ (E.slots i).core.tree.array.IsZero),
    ∃ h' : ¬ (D.slots (p.slot i)).core.tree.array.IsZero,
      D.firstExponent (p.slot i) h' = raiseExponent p.node (E.firstExponent i h) ∧
      D.division (p.slot i) h' = p.raise (E.division i h) ∧
      ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a),
        D.history.value (D.division (p.slot i) h') x =
          E.history.value (E.division i h) (p.project x)

theorem SameStage.leading (h : p.SameStage sub) : p.Leading := by
  intro i hn
  have hn' := (h.2.2.2.2 i).nonzero hn
  have first := (h.2.2.2.2 i).first hn hn'
  have neg (γ : Space E.m) : extendScaleCoefficient p.node (-γ) =
      -extendScaleCoefficient p.node γ := by
    funext j
    by_cases hj : j ∈ Set.range p.node
    · obtain ⟨l,rfl⟩ := hj
      simp
    · rw [Pi.neg_apply, extendScaleCoefficient_new _ _ _ hj,
        extendScaleCoefficient_new _ _ _ hj, neg_zero]
  have eq : D.division (p.slot i) hn' = p.raise (E.division i hn) := by
    simp only [Endpoint.division, first, raiseExponent, exponentCoordinates_ofCoordinates,
      Retention.raise, PacketFormula.map, neg]
  refine ⟨hn', first, eq, ?_⟩
  rw [eq]
  exact h.values _

#print axioms arrays.first
#print axioms SameStage.leading

end Retention
end Hilbert16.CleanRoom
