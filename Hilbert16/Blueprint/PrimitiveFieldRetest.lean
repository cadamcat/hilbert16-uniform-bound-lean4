import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RetestExtractionIdentity
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Retests of a field's primitive flag data

A retest of a finite chart recipe first retests the primitive data on the
refined flag, then the recipe (`04-calculus.tex:1107–1144`). For the flag data
of a field this means: every background packet's terminal coefficient germs,
on each lateral determination, are the finite Taylor extraction of the source
background germs along the input's insertion, ordinary map and increments; the
selected real backgrounds are those of the source at the mapped point; and the
old dependent nodes keep their affine relations, which do not read the unused
inserted nodes. Those nodes contribute only the identity transitions of the
insertion (`Retest.FlagInsertion.map` gives them exponent zero), before the
pullback introduces their actual dependence.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open Elimination

/-- The current scale of a core at a real point, as `RealPacketField.scale` reads it. -/
def PacketCore.currentScale {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (x : Space (n + k)) (i : Fin m) : ℝ := by
  classical
  exact if hx : x ∈ C.realDomain then Real.exp (C.realLogarithm x hx i).value.re else 1

theorem RealPacketField.scale_eq_currentScale {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b) :
    P.scale = P.core.currentScale := rfl

/-- The primitive flag data of the source core `C`, retested on the target
`context` along an insertion, a node embedding, a map with its source room, an
ordinary map and strictly positive increment packets.
- `background_array`: terminal coefficient germs of every source background
  packet, on each lateral determination, extracted by the finite Taylor
  operator, are the target's background germs at the old node;
- `background_value`: the selected real background of an old node is the
  source's at the mapped point (the same lateral recipe);
- `dependent`, `relations`: old dependent nodes stay dependent with the same
  affine coefficients on old nodes;
- `unused`: their relations do not read the inserted nodes.
Source: `04-calculus.tex:1107–1144`; `05-elimination.tex:1038–1051`;
`06-additive.tex:108–120,1713–1748`; `02-flags.tex:93–105`. -/
structure PrimitiveFlagRetest {Tag TargetTag : Type} {m n k m' n' k' : ℕ}
    {F : FlagSignature m k} {b : Space n} {F' : FlagSignature m' k'} {b' : Space n'}
    (C : PacketCore Tag F n b) (context : RealPacketField TargetTag F' n' b')
    (insertion : Retest.FlagInsertion m m') (oldNode : Fin m ↪o Fin m')
    (map : Space (n' + k') → Space (n + k))
    (source_room : ∀ x ∈ context.core.realDomain, map x ∈ C.realDomain)
    (ordinary : Space n' → Space n) (ordinary_analytic : AnalyticAt ℝ ordinary b')
    (ordinary_base : ordinary b' = b)
    (increment : Fin n → RealPacketField TargetTag F' n' b')
    (increment_positive : ∀ j sign ν, ν ≤ 0 →
      ((increment j).core.tree.array sign).coeff ν = 0) : Prop where
  background_array : ∀ l sign ν,
    (retestExtraction insertion ordinary ordinary_analytic ordinary_base
      (fun j => (increment j).core.tree.array) increment_positive
      (C.backgroundAtlas l).tree.array).apply sign ν =
    (pairedArrayInChart ()
      (context.core.backgroundAtlas (oldNode l)).tree.array sign).coeff ν
  background_value : ∀ x (hx : x ∈ context.core.realDomain) i,
    (context.core.realBackground x hx (oldNode i)).value =
      (C.realBackground (map x) (source_room x hx) i).value
  dependent : ∀ i, i ∉ Set.range F.freeNode → oldNode i ∉ Set.range F'.freeNode
  relations : ∀ i, i ∉ Set.range F.freeNode → ∀ l,
    F'.coefficient (oldNode i) (oldNode l) = F.coefficient i l
  unused : ∀ i, i ∉ Set.range F.freeNode → ∀ j, j ∉ Set.range oldNode →
    F'.coefficient (oldNode i) j = 0

set_option linter.unusedVariables false in
/-- The primitive-data retest of a `FieldRetestInput`, indexed by the input's
source/target fields up to `increment_identity`. The primitive diagram reads the source core, the target
context, the insertion, the node embedding, the map with its source room, the
ordinary map and the increment arrays; the other indices pin it to the input.
Source: `04-calculus.tex:1107–1144`; `05-elimination.tex:1038–1051`. -/
abbrev PrimitiveFieldRetest {Tag TargetTag : Type} {m n k scaleCount ordinaryCount freeCount : ℕ}
    {F : FlagSignature m k} {b : Space n} {signature : FlagSignature scaleCount freeCount}
    {point : Space ordinaryCount}
    (C : PacketCore Tag F n b)
    (context : RealPacketField TargetTag signature ordinaryCount point)
    (insertion : Retest.FlagInsertion m scaleCount)
    (oldNode : Fin m ↪o Fin scaleCount) (oldFree : Fin k ↪o Fin freeCount)
    (free_node : ∀ j, oldNode (F.freeNode j) = signature.freeNode (oldFree j))
    (exponent_coordinates : ∀ ν i,
      exponentCoordinates scaleCount (insertion.map (exponentOfCoordinates m ν)) (oldNode i) =
        ν i)
    (exponent_zero_elsewhere : ∀ ν j, j ∉ Set.range oldNode →
      exponentCoordinates scaleCount (insertion.map (exponentOfCoordinates m ν)) j = 0)
    (map : Space (ordinaryCount + freeCount) → Space (n + k))
    (analytic : AnalyticOnNhd ℝ map context.core.realDomain)
    (source_room : ∀ x ∈ context.core.realDomain, map x ∈ C.realDomain)
    (current_scales : ∀ x ∈ context.core.realDomain, ∀ i,
      C.currentScale (map x) i = context.scale x (oldNode i))
    (free_recovery : ∀ x ∈ context.core.realDomain, ∀ j,
      map x (Fin.natAdd n j) = x (Fin.natAdd ordinaryCount (oldFree j)))
    (liftMap : TargetTag → Tag)
    (lifts : ∀ x ∈ context.core.realDomain,
      C.realLift (map x) = liftMap (context.core.realLift x))
    (ordinary : Space ordinaryCount → Space n)
    (ordinary_analytic : AnalyticAt ℝ ordinary point)
    (ordinary_base : ordinary point = b)
    (increment : Fin n → RealPacketField TargetTag signature ordinaryCount point)
    (increment_flag : ∀ j, SamePacketFlag context (increment j))
    (increment_room : ∀ j, context.core.realDomain ⊆ (increment j).core.realDomain)
    (increment_positive : ∀ j sign ν, ν ≤ 0 →
      ((increment j).core.tree.array sign).coeff ν = 0)
    (increment_identity : ∀ j x, x ∈ context.core.realDomain →
      (increment j).value x = map x (Fin.castAdd k j) -
        ordinary (fun l => x (Fin.castAdd freeCount l)) j) : Prop :=
  PrimitiveFlagRetest C context insertion oldNode map source_room ordinary ordinary_analytic
    ordinary_base increment increment_positive

/-- Two representatives of equal lifted functions at equal lifts have the same
value at one independent input. -/
private theorem representativeAt_value_eq {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} (hg : g₁ = g₂) {l₁ l₂ : Tag} (hl : l₁ = l₂)
    {x : ComplexSpace d} (r₁ : RepresentativeAt g₁ l₁ x) (r₂ : RepresentativeAt g₂ l₂ x) :
    r₁.value = r₂.value := by
  subst hg
  subst hl
  exact g₁.overlap r₁.representative r₂.representative
    (r₁.same_lift.trans r₂.same_lift.symm) ⟨r₁.contains, r₂.contains⟩

/-- The primitive diagram of `D` is one of `C` when `D` keeps
the same background packets and band backgrounds, and the same real lifts
(a restriction, a same-flag copy or a normalization of `C`). -/
theorem PrimitiveFlagRetest.of_core {Tag TargetTag : Type} {m n k m' n' k' : ℕ}
    {F : FlagSignature m k} {b : Space n} {F' : FlagSignature m' k'} {b' : Space n'}
    {C D : PacketCore Tag F n b}
    (hatlas : D.backgroundAtlas = C.backgroundAtlas)
    (hbackground : D.background = C.background)
    (hlift : ∀ x ∈ D.realDomain, D.realLift x = C.realLift x)
    {context : RealPacketField TargetTag F' n' b'}
    {insertion : Retest.FlagInsertion m m'} {oldNode : Fin m ↪o Fin m'}
    {map : Space (n' + k') → Space (n + k)}
    {source_roomD : ∀ x ∈ context.core.realDomain, map x ∈ D.realDomain}
    {ordinary : Space n' → Space n} {ordinary_analytic : AnalyticAt ℝ ordinary b'}
    {ordinary_base : ordinary b' = b}
    {increment : Fin n → RealPacketField TargetTag F' n' b'}
    {increment_positive : ∀ j sign ν, ν ≤ 0 →
      ((increment j).core.tree.array sign).coeff ν = 0}
    (h : PrimitiveFlagRetest D context insertion oldNode map source_roomD ordinary
      ordinary_analytic ordinary_base increment increment_positive)
    (source_room : ∀ x ∈ context.core.realDomain, map x ∈ C.realDomain) :
    PrimitiveFlagRetest C context insertion oldNode map source_room ordinary
      ordinary_analytic ordinary_base increment increment_positive where
  background_array l sign ν := by
    have h1 := h.background_array l sign ν
    rw [hatlas] at h1
    exact h1
  background_value x hx i := by
    rw [h.background_value x hx i]
    have hfb : D.firstBand = C.firstBand :=
      Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
    have hg : D.background true D.firstBand i = C.background true C.firstBand i := by
      rw [hbackground, hfb]
    have hl : D.realLift (map x) = C.realLift (map x) := hlift (map x) (source_roomD x hx)
    exact representativeAt_value_eq hg hl _ _
  dependent := h.dependent
  relations := h.relations
  unused := h.unused

/-- Transport of a primitive diagram along `SamePacketFlag P Q`. -/
theorem PrimitiveFlagRetest.ofSamePacketFlag {Tag TargetTag : Type} {m n k m' n' k' : ℕ}
    {F : FlagSignature m k} {b : Space n} {F' : FlagSignature m' k'} {b' : Space n'}
    {P Q : RealPacketField Tag F n b} (hflag : SamePacketFlag P Q)
    {context : RealPacketField TargetTag F' n' b'}
    {insertion : Retest.FlagInsertion m m'} {oldNode : Fin m ↪o Fin m'}
    {map : Space (n' + k') → Space (n + k)}
    {source_roomQ : ∀ x ∈ context.core.realDomain, map x ∈ Q.core.realDomain}
    {ordinary : Space n' → Space n} {ordinary_analytic : AnalyticAt ℝ ordinary b'}
    {ordinary_base : ordinary b' = b}
    {increment : Fin n → RealPacketField TargetTag F' n' b'}
    {increment_positive : ∀ j sign ν, ν ≤ 0 →
      ((increment j).core.tree.array sign).coeff ν = 0}
    (h : PrimitiveFlagRetest Q.core context insertion oldNode map source_roomQ ordinary
      ordinary_analytic ordinary_base increment increment_positive)
    (source_room : ∀ x ∈ context.core.realDomain, map x ∈ P.core.realDomain) :
    PrimitiveFlagRetest P.core context insertion oldNode map source_room ordinary
      ordinary_analytic ordinary_base increment increment_positive :=
  PrimitiveFlagRetest.of_core hflag.background_atlas hflag.background
    hflag.lift h source_room

/-- The identity primitive diagram of a field on itself, along an insertion
that fixes every exponent, with zero increment arrays. -/
theorem PrimitiveFlagRetest.identity {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (insertion : Retest.FlagInsertion m m)
    (hins : ∀ ν, insertion.map ν = ν)
    (increment : Fin n → RealPacketField Tag F n b)
    (increment_positive : ∀ j sign ν, ν ≤ 0 →
      ((increment j).core.tree.array sign).coeff ν = 0)
    (hzero : ∀ j, (increment j).core.tree.array.IsZero) :
    PrimitiveFlagRetest P.core P insertion (OrderIso.refl (Fin m)).toOrderEmbedding
      (fun x => x) (fun _ hx => hx) (fun x => x) analyticAt_id rfl increment
      increment_positive where
  background_array _ sign ν :=
    retestExtraction_identity_apply insertion hins (fun j => (increment j).core.tree.array)
      increment_positive hzero _ sign ν
  background_value _ _ _ := rfl
  dependent _ hi := hi
  relations _ _ _ := rfl
  unused _ _ j hj := absurd ⟨j, rfl⟩ hj

#print axioms PrimitiveFlagRetest.of_core
#print axioms PrimitiveFlagRetest.ofSamePacketFlag
#print axioms PrimitiveFlagRetest.identity

end Hilbert16.Blueprint
