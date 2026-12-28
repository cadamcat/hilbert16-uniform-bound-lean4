import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Pulling a fixed stage back along an ordinary input map

The real and complex maps are fixed before selecting any new core.
The new operands keep a common room, the same actual lift on the
independent coordinates and the ordinary pullbacks of the old germs.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

/-- All constructed scalars on one stage share the full lift and
the real room. Source: `04-calculus.tex:95–109,223–241,1089–1105`. -/
def Common (K : Fin (d + 1) → PacketCore Tag F l c) : Prop :=
  Compatible (K 0) K ∧ (∀ i, (K i).realDomain = (K 0).realDomain) ∧
  (∀ i, (K i).tree.array.IsPositive) ∧
  JointGrowth.Recorded (K 0) K ∧ ∀ i x, x ∈ (K i).realDomain → ((K i).realFunction x).im = 0

/-- The solver only reads the individual data of the context and its equations. -/
def SeparateCommon (K : Fin (d + 1) → PacketCore Tag F l c) : Prop :=
  Compatible (K 0) K ∧ (∀ i, (K i).realDomain = (K 0).realDomain) ∧
  (∀ i, (K i).tree.array.IsPositive) ∧
  (∀ i, ComplexDatumLaw (K i)) ∧ ∀ i x, x ∈ (K i).realDomain → ((K i).realFunction x).im = 0

theorem Common.separate {K : Fin (d + 1) → PacketCore Tag F l c} (h : Common K) : SeparateCommon K :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.complex, h.2.2.2.2⟩

instance {K : Fin (d + 1) → PacketCore Tag F l c} : Coe (Common K) (SeparateCommon K) :=
  ⟨Common.separate⟩

def fields (K : Fin (d + 1) → PacketCore Tag F l c) (h : SeparateCommon K) (i : Fin (d + 1)) :=
  realize (K i) (h.2.2.2.1 i) (h.2.2.2.2 i)

theorem ready_fields (K : Fin (d + 1) → PacketCore Tag F l c) (h : Common K) :
    Ready (fields K h) :=
  ⟨h.2.2.2.1, h.2.2.1, h.1, h.2.1⟩

theorem solverReady_fields (K : Fin (d + 1) → PacketCore Tag F l c) (h : SeparateCommon K) :
    SolverReady (fields K h) :=
  ⟨h.2.2.2.1, h.2.2.1, h.1, h.2.1⟩

/-- Each old determination is available on its inverse image, and each
new determination agrees there with the pullback of an old one.
The old input must already belong to the old representative room.
Source: `04-calculus.tex:95–109,1107–1137`. -/
def localPullback (π : ComplexSpace (l + k) → ComplexSpace (n + k))
    (old : LiftedFunction Tag (n + k)) (new : LiftedFunction Tag (l + k)) : Prop :=
  (∀ r x, x ∈ new.domain r →
    ∃ u : RepresentativeAt old (new.tag r) (π x),
      new.value r =ᶠ[𝓝 x] old.value u.representative ∘ π) ∧
  ∀ t x (u : RepresentativeAt old t (π x)), ∃ v : RepresentativeAt new t x,
    new.value v.representative =ᶠ[𝓝 x] old.value u.representative ∘ π

/-- Literal smooth pullback keeps the original representative, including
its original tag, throughout its inverse image.
Source: `04-calculus.tex:95–109,1107–1137`. -/
theorem localPullback_smooth (π : ComplexSpace (l + k) → ComplexSpace (n + k))
    (hπ : ContDiff ℝ ⊤ π) (old : LiftedFunction Tag (n + k)) :
    localPullback (n := n) (l := l) (k := k) π old (old.smoothPullback π hπ) := by
  constructor
  · intro r x hx
    exact ⟨⟨r,hx,rfl⟩, EventuallyEq.rfl⟩
  · intro t x u
    exact ⟨⟨u.representative,u.contains,u.same_lift⟩, EventuallyEq.rfl⟩

#print axioms localPullback_smooth

def ordinaryGerms (φ : Space l → Space n) (old : PairedArray m n b)
    (new : PairedArray m l c) : Prop :=
  ∀ sign ν, let f := ((old sign).coeff ν : Germ (𝓝 b) ℂ)
            ((new sign).coeff ν : Germ (𝓝 c) ℂ) = ((Quotient.out f ∘ φ) : Germ (𝓝 c) ℂ)

/-- Simultaneous restriction of the old scalars, including the
background packets and both signs of their terminal data.
Source: `04-calculus.tex:95–127,1089–1137`, `05-elimination.tex:48–58,723–748`. -/
def Pull (φ : Space l → Space n) (π : Space (l + k) → Space (n + k))
    (complexInput : ComplexSpace (l + k) → ComplexSpace (n + k))
    (X : RealPacketField Tag F n b) (Z : PacketCore Tag F l c) : Prop :=
  Z.freeDomain = X.core.freeDomain ∧
  (∀ x, x ∈ Z.realDomain ↔ π x ∈ X.core.realDomain) ∧
  (∀ x ∈ Z.realDomain, Z.realFunction x = (X.value (π x) : ℂ) ∧
    Z.realScaleFunction x = X.scale (π x)) ∧
  Z.realLift = X.core.realLift ∘ π ∧
  localPullback complexInput X.core.central Z.central ∧
  (∀ sign α, localPullback complexInput (X.core.raw sign α) (Z.raw sign α)) ∧
  (∀ sign j i, localPullback complexInput (X.core.logarithm sign j i) (Z.logarithm sign j i)) ∧
  (∀ i, localPullback complexInput (X.core.backgroundAtlas i).central (Z.backgroundAtlas i).central) ∧
  (∀ i sign α, localPullback complexInput ((X.core.backgroundAtlas i).raw sign α)
    ((Z.backgroundAtlas i).raw sign α)) ∧
  ordinaryGerms φ X.core.tree.array Z.tree.array ∧
  (∀ i, ordinaryGerms φ (X.core.backgroundAtlas i).tree.array (Z.backgroundAtlas i).tree.array) ∧
  Z.PrimitiveLift = X.core.PrimitiveLift ∧ ∀ t, HEq (Z.primitiveLift t) (X.core.primitiveLift t)

variable (Y : Fin (d + 1) → RealPacketField Tag F n b)

def Pullback (c : Space l) (φ : Space l → Space n) (π : Space (l + k) → Space (n + k))
    (complexInput : ComplexSpace (l + k) → ComplexSpace (n + k)) :=
  {K : Fin (d + 1) → PacketCore Tag F l c //
    Common K ∧ ∀ i, Pull φ π complexInput (Y i) (K i)}

open Classical in
def pull (c : Space l) (φ : Space l → Space n) (π : Space (l + k) → Space (n + k))
    (complexInput : ComplexSpace (l + k) → ComplexSpace (n + k)) :
    Option (Pullback Y c φ π complexInput) :=
  if ready : Nonempty (Pullback Y c φ π complexInput) then some ready.some else none

def pulled {c : Space l} {φ : Space l → Space n} {π : Space (l + k) → Space (n + k)}
    {complexInput : ComplexSpace (l + k) → ComplexSpace (n + k)}
    (ok : (pull Y c φ π complexInput).isSome) :=
  fields ((pull Y c φ π complexInput).get ok).val ((pull Y c φ π complexInput).get ok).property.1

#print axioms ready_fields
#print axioms pull

end Hilbert16.CleanRoom.Stage
