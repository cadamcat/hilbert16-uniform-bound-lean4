import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ChartRing
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.FormalRules
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-! # The raw functions of one depth as arrays over functions

A reading of a finite or infinite family of atlases at a sign and a depth chooses, with one common tag, a
representative of some of their raw functions. The raw functions of the reachable labels of this depth are then the
coefficients of an array over the ring of functions of a reading and a point of the old chart. The coefficient rules
over this ring use the independent derivatives in the unknowns, the raw functions of the owning derivative symbols
and of the equations, and the pointwise reciprocal of the Jacobian of the equations at the zero prefix. They give the
re-expanded raw functions of the old chart.
Source: `04-calculus.tex:95–109,356–402,968–977,1018–1049,1086–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

section Labels

variable {m : ℕ}

/-- The label of depth `p` of an exponent. -/
def prefixOf (p : Fin (m + 1)) (ν : FlagExponent m) : Space p.val :=
  fun l => exponentCoordinates m ν ⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_of_lt_succ p.isLt)⟩

/-- The exponent of a label of depth `p`, with zero later coordinates. -/
def ofPrefix (p : Fin (m + 1)) (α : Space p.val) : FlagExponent m :=
  exponentOfCoordinates m fun l => if h : l.val < p.val then α ⟨l.val, h⟩ else 0

theorem ofPrefix_coordinates (p : Fin (m + 1)) (α : Space p.val) (l : Fin m) :
    exponentCoordinates m (ofPrefix p α) l = if h : l.val < p.val then α ⟨l.val, h⟩ else 0 := by
  rw [ofPrefix, exponentCoordinates_ofCoordinates]

theorem prefixOf_ofPrefix (p : Fin (m + 1)) (α : Space p.val) : prefixOf p (ofPrefix p α) = α := by
  funext l
  rw [prefixOf, ofPrefix_coordinates, dite_eq_left l.isLt]

theorem ofPrefix_prefixOf (p : Fin (m + 1)) (ν : FlagExponent m) : ofPrefix p (prefixOf p ν) = cut p.val ν :=
  coordinates_ext fun l => by
    rw [ofPrefix_coordinates, cut_coordinates]
    split_ifs <;> rfl

theorem ofPrefix_cut (p : Fin (m + 1)) (α : Space p.val) : cut p.val (ofPrefix p α) = ofPrefix p α := by
  rw [← ofPrefix_prefixOf, prefixOf_ofPrefix]

theorem ofPrefix_zero (p : Fin (m + 1)) : ofPrefix p 0 = 0 :=
  coordinates_ext fun l => by
    rw [ofPrefix_coordinates, coordinates_zero]
    split_ifs <;> rfl

theorem prefixOf_zero (p : Fin (m + 1)) : prefixOf p 0 = 0 := by
  rw [← ofPrefix_zero p, prefixOf_ofPrefix]

/-- A set of exponents with left finite sets of successors is left finite at every prefix.
Source: `04-calculus.tex:245–285`. -/
theorem prefixLeftFinite_of_children {S : Set (FlagExponent m)}
    (h : ∀ (j : Fin m) (α : Space j.val) (M : ℝ), (Calculation.formalChildren S j α ∩ Iic M).Finite) :
    PrefixLeftFinite S := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine ⟨fun M => (h 0 (fun l => l.elim0) M).subset ?_, fun a => ih fun j α M => (h j.succ (Fin.cons a α) M).subset ?_⟩
    · rintro x ⟨⟨ν, hν, rfl⟩, hM⟩
      refine ⟨⟨exponentCoordinates (m + 1) ν, ?_, funext fun l => l.elim0, rfl⟩, hM⟩
      rw [exponentOfCoordinates_coordinates]
      exact hν
    · rintro x ⟨⟨ν, hν, before, rfl⟩, hM⟩
      refine ⟨⟨Fin.cons a ν, ?_, ?_, rfl⟩, hM⟩
      · change toLex (a, exponentOfCoordinates m (Fin.tail (Fin.cons a ν : Space (m + 1)))) ∈ S
        rw [Fin.tail_cons]
        exact hν
      · subst before
        funext l
        refine Fin.cases rfl (fun l => rfl) l

variable {n : ℕ} {b : Space n}

/-- The children of a label with the zero child of a zero prefix. The raw function of an absent child vanishes, so a
transition may always contain it. -/
def steps (T : PacketTree m n b) (sign : Bool) (l : Fin m) (α : Space l.val) : Set ℝ :=
  T.children sign l α ∪ {a | α = 0 ∧ a = 0}

theorem steps_finite (T : PacketTree m n b) (sign : Bool) (l : Fin m) (α : Space l.val) (M : ℝ) :
    (steps T sign l α ∩ Iic M).Finite :=
  ((T.children_left_finite sign l α M).union (Set.finite_singleton (0 : ℝ))).subset fun _ h =>
    h.1.elim (fun g => Or.inl ⟨g, h.2⟩) fun g => Or.inr g.2

/-- The labels of depth `p` which are reached in a tree. The zero labels are always reached. -/
def reachable (T : PacketTree m n b) (sign : Bool) (p : ℕ) : Set (FlagExponent m) :=
  {ν | cut p ν = ν ∧ ∀ l : Fin m, l.val < p →
    exponentCoordinates m ν l ∈ steps T sign l (PacketLabel.takePrefix (exponentCoordinates m ν) l)}

theorem zero_reached (T : PacketTree m n b) (sign : Bool) (p : ℕ) : (0 : FlagExponent m) ∈ reachable T sign p :=
  ⟨cut_zero p, fun l _ => Or.inr ⟨funext fun _ => coordinates_zero _, coordinates_zero l⟩⟩

theorem reachable_finite (T : PacketTree m n b) (sign : Bool) (p : ℕ) : PrefixLeftFinite (reachable T sign p) := by
  refine prefixLeftFinite_of_children fun j α M => ?_
  by_cases h : j.val < p
  · refine (steps_finite T sign j α M).subset ?_
    rintro a ⟨⟨ν, hν, rfl, rfl⟩, hM⟩
    have := hν.2 j h
    rw [exponentCoordinates_ofCoordinates] at this
    exact ⟨this, hM⟩
  · refine (Set.finite_singleton (0 : ℝ)).subset ?_
    rintro a ⟨⟨ν, hν, _, rfl⟩, _⟩
    have := coordinate_of_cut hν.1 (not_lt.mp h)
    rw [exponentCoordinates_ofCoordinates] at this
    exact this

end Labels

variable {Tag : Type} {m k N : ℕ} {F : FlagSignature m k} {b : Space N} {σ : Type}

/-- Representatives of some raw functions of a family of atlases, at one sign and depth and with one tag. The
representatives of one raw function agree where they overlap, so they give one function on the union of their domains.
Source: `04-calculus.tex:95–109`. -/
structure Reading (At : σ → PacketAtlas Tag F N b) (sign : Bool) (p : Fin (m + 1)) where
  tag : Tag
  rep : ∀ s (α : Space p.val), Set ((At s).raw sign ⟨p, α⟩).Representative
  same : ∀ s α, ∀ r ∈ rep s α, ((At s).raw sign ⟨p, α⟩).tag r = tag

namespace Reading

variable {At : σ → PacketAtlas Tag F N b} {sign : Bool} {p : Fin (m + 1)}

/-- A reading with at most one representative of every raw function. -/
def Single (ρ : Reading At sign p) : Prop := ∀ s α, (ρ.rep s α).Subsingleton

/-- The domain of a raw function under a reading. -/
def domain (s : σ) (α : Space p.val) (ρ : Reading At sign p) : Set (ComplexSpace (N + k)) :=
  {x | ∃ r ∈ ρ.rep s α, x ∈ ((At s).raw sign ⟨p, α⟩).domain r}

open Classical in
/-- The value of a raw function under a reading. -/
def value (s : σ) (α : Space p.val) (ρ : Reading At sign p) : ComplexSpace (N + k) → ℂ := fun x =>
  if h : x ∈ domain s α ρ then ((At s).raw sign ⟨p, α⟩).value h.choose x else 0

/-- Under a reading, a raw function is each of its representatives on the domain of the representative. -/
theorem value_eq {s : σ} {α : Space p.val} {ρ : Reading At sign p} {r : ((At s).raw sign ⟨p, α⟩).Representative}
    (hr : r ∈ ρ.rep s α) : EqOn (value s α ρ) (((At s).raw sign ⟨p, α⟩).value r) (((At s).raw sign ⟨p, α⟩).domain r) := by
  classical
  intro x hx
  have h : x ∈ domain s α ρ := ⟨r, hr, hx⟩
  rw [value, dite_eq_left h]
  exact ((At s).raw sign ⟨p, α⟩).overlap _ _ ((ρ.same s α _ h.choose_spec.1).trans (ρ.same s α r hr).symm)
    ⟨h.choose_spec.2, hx⟩

theorem domain_open (s : σ) (α : Space p.val) (ρ : Reading At sign p) : IsOpen (domain s α ρ) := by
  have : domain s α ρ = ⋃ r ∈ ρ.rep s α, ((At s).raw sign ⟨p, α⟩).domain r := by
    ext x
    simp [domain]
  rw [this]
  exact isOpen_biUnion fun r _ => LiftedFunction.domain_open _ r

theorem value_smooth {s : σ} {α : Space p.val} {ρ : Reading At sign p} {x : ComplexSpace (N + k)} (h : x ∈ domain s α ρ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (value s α ρ) x := by
  obtain ⟨r, hr, hx⟩ := h
  have near := (((At s).raw sign ⟨p, α⟩).domain_open r).mem_nhds hx
  exact ((((At s).raw sign ⟨p, α⟩).smooth r).contDiffAt near).congr_of_eventuallyEq (Filter.mem_of_superset near (value_eq hr))

end Reading

/-- Functions of a reading and a point of the old chart. -/
abbrev Readings (At : σ → PacketAtlas Tag F N b) (sign : Bool) (p : Fin (m + 1)) : Type :=
  Reading At sign p → ComplexSpace (N + k) → ℂ

/-- The raw functions of one atlas at the reachable labels of a depth which lie in a given set, as an array.
Source: `04-calculus.tex:95–158`. -/
def rawArray (At : σ → PacketAtlas Tag F N b) (sign : Bool) (p : Fin (m + 1)) (s : σ) (L : Set (FlagExponent m)) :
    CoefficientArray m (Readings At sign p) where
  coeff ν := open Classical in if ν ∈ reachable (At s).tree sign p.val ∩ L then Reading.value s (prefixOf p ν) else 0
  prefixLeftFinite := (reachable_finite (At s).tree sign p.val).mono fun ν hν => by
    by_contra h
    exact hν (ite_eq_right fun h' => h h'.1)

section Coefficients

variable {At : σ → PacketAtlas Tag F N b} {sign : Bool} {p : Fin (m + 1)}

theorem rawArray_of_mem {s : σ} {L : Set (FlagExponent m)} {ν : FlagExponent m}
    (h : ν ∈ reachable (At s).tree sign p.val ∩ L) : (rawArray At sign p s L).coeff ν = Reading.value s (prefixOf p ν) := by
  classical
  exact ite_eq_left h

theorem rawArray_of_notMem {s : σ} {L : Set (FlagExponent m)} {ν : FlagExponent m}
    (h : ν ∉ reachable (At s).tree sign p.val ∩ L) : (rawArray At sign p s L).coeff ν = 0 := by
  classical
  exact ite_eq_right h

end Coefficients

/-- The labels at which the re-expanded scalar is read: all labels, or the nonnegative ones, when its negative
children at the zero prefix are removed. Source: `04-calculus.tex:494–537`. -/
def mainLabels (m : ℕ) : Bool → Set (FlagExponent m)
  | true => nonnegExponents m
  | false => univ

/-! ### The rules over the raw functions of the old chart -/

section Rules

variable {n q : ℕ} {b : Space n} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- The atlases of the re-expansion of one scalar: the scalar, the equations, and the owning derivative symbols of the
logarithms in the unknowns. Source: `04-calculus.tex:356–402,968–977,1086–1093`. -/
inductive Source (m q : ℕ)
  | main
  | equation (r : Fin q)
  | symbol (j : Fin m) (i : Fin q) (imaginary : Bool)

/-- The packet atlas of a source. -/
def packetAtlas (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) :
    Source m q → PacketAtlas Tag F (n + q) (Fin.append b u)
  | .main => A
  | .equation r => (P.equation r).toPacketAtlas
  | .symbol j i imaginary => (symbols j (unknownDerivativeSlot n k i imaginary)).atlas

/-- The atlas of a source, read as its ordinary coefficients at the terminal depth. Source: `04-calculus.tex:90–109,356–402`. -/
def sourceAtlas (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (s : Source m q) :
    PacketAtlas Tag F (n + q) (Fin.append b u) := filled (packetAtlas symbols A s)

/-- In the bands the raw functions of a source are those of its packet. -/
theorem sourceAtlas_band (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (s : Source m q)
    (sign : Bool) (j : Fin m) (α : Space j.castSucc.val) :
    (sourceAtlas symbols A s).raw sign ⟨j.castSucc, α⟩ = (packetAtlas symbols A s).raw sign ⟨j.castSucc, α⟩ := filledRaw_band _ _ _ _

/-- The coordinate of an unknown on the old chart. -/
def unknownCoordinate (n k : ℕ) {q : ℕ} (i : Fin q) : Fin ((n + q) + k) := Fin.castAdd k (Fin.natAdd n i)

variable (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))
  (sign : Bool) (p : Fin (m + 1))

/-- The rules before the equations are solved. The equations are read at the nonnegative labels, and the symbol of the
node `j`, below that node, at the labels which start there with a nonnegative entry.
Source: `04-calculus.tex:356–402,494–537,1018–1049`. -/
def openRules : ArrayRules m q (Readings (sourceAtlas symbols A) sign p) where
  scalar :=
    { toFun := fun c _ _ => c
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  deriv i f := fun ρ => wirt (unknownCoordinate n k i) (f ρ)
  deriv_zero i := funext fun _ => wirt_zero _
  symbol j i := open Classical in if j.val < p.val then
      CoefficientArray.constantHom m _ (fun _ _ => 1 / 2) * (rawArray (sourceAtlas symbols A) sign p (.symbol j i false)
          (firstExponents j) - CoefficientArray.constantHom m _ (fun _ _ => Complex.I) *
        rawArray (sourceAtlas symbols A) sign p (.symbol j i true) (firstExponents j))
    else 0
  equation r := rawArray (sourceAtlas symbols A) sign p (.equation r) (nonnegExponents m)
  inverse _ _ _ := 0
  seeds j := fullOwningSeeds P sign j

/-- The Jacobian of the equations at the zero prefix. Source: `04-calculus.tex:968–977`. -/
def zeroJacobian : Readings (sourceAtlas symbols A) sign p :=
  Matrix.det fun r l => (openRules symbols A sign p).deriv l (((openRules symbols A sign p).equation r).coeff 0)

/-- The coefficient rules over the raw functions of the old chart, with the pointwise reciprocal of the Jacobian.
Source: `04-calculus.tex:356–402,968–977,1018–1049`. -/
def rawRules : ArrayRules m q (Readings (sourceAtlas symbols A) sign p) :=
  (openRules symbols A sign p).solve fun ρ x => (zeroJacobian symbols A sign p ρ x)⁻¹

/-! ### The old labels which are read -/

/-- The labels at which the raw functions of a source are read. Source: `04-calculus.tex:356–402,494–537`. -/
def sourceLabels (clean : Bool) : Source m q → Set (FlagExponent m)
  | .main => mainLabels m clean
  | .equation _ => nonnegExponents m
  | .symbol i _ _ => firstExponents i

/-- The sources which a depth reads: the symbols of the nodes before it. -/
def Source.At (d : ℕ) : Source m q → Prop
  | .symbol i _ _ => i.val < d
  | _ => True

/-- The labels of a source which are read at a depth. -/
def readLabels (clean sign : Bool) (s : Source m q) (d : ℕ) : Set (FlagExponent m) :=
  reachable (sourceAtlas symbols A s).tree sign d ∩ sourceLabels clean s

/-- The old raw functions which the re-expansion reads at a depth. Source: `04-calculus.tex:1018–1049,1086–1105`. -/
def oldLabels (clean sign : Bool) (p : Fin (m + 1)) : Set (Source m q × Space p.val) :=
  {a | Source.At p.val a.1 ∧ ofPrefix p a.2 ∈ readLabels symbols A clean sign a.1 p.val}

theorem mem_oldLabels {clean sign : Bool} {p : Fin (m + 1)} {s : Source m q} (hs : Source.At p.val s) {ν : FlagExponent m}
    (hν : ν ∈ readLabels symbols A clean sign s p.val) : (s, prefixOf p ν) ∈ oldLabels symbols A clean sign p := by
  refine ⟨hs, ?_⟩
  change ofPrefix p (prefixOf p ν) ∈ _
  rw [ofPrefix_prefixOf, hν.1.1]
  exact hν

end Rules

section Series

variable {n q : ℕ} {b : Space n} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean sign : Bool)
  (p : Fin (m + 1))

/-- The re-expanded array of depth `p` at an exponent: after one step at each node before `p`.
Source: `04-calculus.tex:1068–1105`. -/
def seriesArray (ν : FlagExponent m) : CoefficientArray m (Readings (sourceAtlas symbols A) sign p) :=
  (rawRules symbols A sign p).run (exponentCoordinates m ν) 0 p.val (rawArray (sourceAtlas symbols A) sign p .main (mainLabels m clean))

/-- The re-expanded raw function of a label, a finite formula in the old raw functions, their derivatives and the
reciprocal Jacobian. Source: `04-calculus.tex:1018–1049,1086–1105`. -/
def seriesValue (α : Space p.val) : Readings (sourceAtlas symbols A) sign p :=
  (seriesArray symbols A clean sign p (ofPrefix p α)).coeff 0

end Series

#print axioms reachable_finite
#print axioms seriesValue

end Hilbert16.CleanRoom.Series
