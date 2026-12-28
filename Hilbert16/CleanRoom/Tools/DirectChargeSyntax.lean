import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentBound
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # The finite literal factors of a direct calculation

Before collecting products and evaluating named slots, record the
literal exponential factors in the actual formula. The upper power
bound is preserved by products, analytic arguments and jets. The
exponents of named slots are nonnegative on their actual chart.
Source: `05-elimination.tex:264–281,283–306,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {d n m k : ℕ}

/-- The literal monomial exponents, before exposing named slots or
collecting arithmetic products. -/
def literalExponents : PacketFormula d n m k → List (Space m)
  | .monomial γ => [γ]
  | .add f g | .mul f g => f.literalExponents ++ g.literalExponents
  | .deriv _ f | .freeDeriv _ f => f.literalExponents
  | .analytic _ _ _ fs => (List.ofFn fun i => (fs i).literalExponents).flatten
  | _ => []

theorem literalExponents_map {d' n' m' k' : ℕ} (f : PacketFormula d n m k)
    (slot : Fin d → Fin d') (ord : Fin n → Fin n') (free : Fin k → Fin k') (exp : Space m → Space m') :
    (f.map slot ord free exp).literalExponents = f.literalExponents.map exp := by
  induction f with
  | add _ _ h g | mul _ _ h g => simp [map,literalExponents,h,g]
  | deriv _ _ h | freeDeriv _ _ h => exact h
  | analytic s G U fs ih =>
    simp only [map,literalExponents]
    rw [List.map_flatten, List.map_ofFn]
    congr 1
    exact congrArg List.ofFn (funext fun j => ih j)
  | _ => rfl

variable {M K : ℕ} {F : FlagSignature M K} {a : ℕ → Space m} {ρ : ℕ → ℝ}

/-- Exposing names adds only monomials of nonnegative order. -/
theorem exposed_literal_upper (A : FlagSequence F) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (f : PacketFormula d n m k) (known : ℕ → Option (Space m))
    (pos : ∀ i : Fin d, ∀ γ, known i.val = some γ → 0 ≤ exponentOfCoordinates m γ)
    (paid : ∀ γ ∈ f.literalExponents, Factors.upper γ a ρ) :
    ∀ γ ∈ (f.expose known).literalExponents, Factors.upper γ a ρ := by
  induction f with
  | base i =>
    rw [expose]
    split
    · next eq =>
      intro γ mem
      obtain rfl := List.mem_singleton.mp mem
      exact Factors.upper.of_nonnegative A same read (pos i _ eq)
    · simp [literalExponents]
  | ordinary | const | monomial => exact paid
  | add f g hf hg | mul f g hf hg =>
    intro γ mem
    rcases List.mem_append.mp mem with left | right
    · exact hf (fun γ seen => paid γ (List.mem_append_left _ seen)) γ left
    · exact hg (fun γ seen => paid γ (List.mem_append_right _ seen)) γ right
  | deriv _ f hf | freeDeriv _ f hf => exact hf paid
  | analytic s G U fs ih =>
    intro γ mem
    obtain ⟨ls,hl,seen⟩ := List.mem_flatten.mp mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
    exact ih j (fun γ seen => paid γ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,seen⟩)) γ seen

/-- Once the literal factors have upper bounds, every collected
product and every inner jet exponent has an upper bound. -/
theorem exponent_upper (A : FlagSequence F) (same : m = M)
    (read : ∀ i j, a i j = A.scale i (Fin.cast same j))
    (units : ∀ᶠ i in atTop, 0 ≤ ρ i) (f : PacketFormula d n m k)
    (paid : ∀ γ ∈ f.literalExponents, Factors.upper γ a ρ) :
    ∀ γ ∈ f.exponents, Factors.upper γ a ρ := by
  have product (f : PacketFormula d n m k) (paid : ∀ γ ∈ f.literalExponents, Factors.upper γ a ρ) :
      ∀ t ∈ f.products, Factors.upper t.1 a ρ := by
    induction f with
    | add f g hf hg =>
      intro t ht
      rcases List.mem_append.mp ht with left | right
      · exact hf (fun γ seen => paid γ (List.mem_append_left _ seen)) t left
      · exact hg (fun γ seen => paid γ (List.mem_append_right _ seen)) t right
    | mul f g hf hg =>
      intro t ht
      obtain ⟨x,hx,found⟩ := List.mem_flatMap.mp ht
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp found
      exact (hf (fun γ seen => paid γ (List.mem_append_left _ seen)) x hx).add
        (hg (fun γ seen => paid γ (List.mem_append_right _ seen)) y hy) units
    | monomial e =>
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact paid e List.mem_cons_self
    | _ =>
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact Factors.upper.of_nonnegative A same read (by rw [exponentOfCoordinates_zero])
  have inner (f : PacketFormula d n m k) (paid : ∀ γ ∈ f.literalExponents, Factors.upper γ a ρ) :
      ∀ γ ∈ f.innerExponents, Factors.upper γ a ρ := by
    induction f with
    | base | ordinary | monomial | const => simp [innerExponents]
    | add f g hf hg | mul f g hf hg =>
      intro γ ht
      rcases List.mem_append.mp ht with left | right
      · exact hf (fun γ seen => paid γ (List.mem_append_left _ seen)) γ left
      · exact hg (fun γ seen => paid γ (List.mem_append_right _ seen)) γ right
    | deriv _ f hf | freeDeriv _ f hf =>
      intro γ ht
      rcases List.mem_append.mp ht with outer | inside
      · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp outer
        exact product f paid t mem
      · exact hf paid γ inside
    | analytic s G U fs ih =>
      intro γ ht
      obtain ⟨ls,hl,seen⟩ := List.mem_flatten.mp ht
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
      have args : ∀ γ ∈ (fs j).literalExponents, Factors.upper γ a ρ := fun γ seen =>
        paid γ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,seen⟩)
      rcases List.mem_append.mp seen with outer | inside
      · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp outer
        exact product (fs j) args t mem
      · exact ih j args γ inside
  intro γ h
  rcases List.mem_append.mp h with outer | inside
  · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp outer
    exact product f paid t mem
  · exact inner f paid γ inside

#print axioms literalExponents_map
#print axioms exposed_literal_upper
#print axioms exponent_upper

end PacketFormula

/-- Read the literal exponents of a store in the fixed flag arity. -/
def Instruction.literalExponents (m : ℕ) : Instruction → List (Space m)
  | .absorb (m := M) f => if h : M = m then f.literalExponents.map (fun γ => γ ∘ Fin.cast h.symm) else []
  | _ => []

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source}

/-- The literal exponential factors of an actual segment. -/
def Segment.literalFactors (C : Segment X I E) : List (Space I.m) :=
  (C.changes.flatMap Change.instructions).flatMap (Instruction.literalExponents I.m)

end Hilbert16.CleanRoom
