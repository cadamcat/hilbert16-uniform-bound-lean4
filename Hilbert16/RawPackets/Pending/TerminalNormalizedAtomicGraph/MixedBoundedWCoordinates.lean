import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.TerminalModels.HolomorphicStableRoom
/-! # Independent bounded-clock and profile coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

abbrev mixedBoundedWParameterCount (S : MixedSpec) := 1 + (S.left.count + S.right.count + S.ordinaryDimension)
abbrev mixedBoundedWFieldCount (S : MixedSpec) := S.left.count + S.right.count + mixedBoundedWParameterCount S

def mixedBoundedWParameter {𝕜 : Type*} (S : MixedSpec) (W : 𝕜)
    (e : Fin S.left.count → 𝕜) (d : Fin S.right.count → 𝕜) (η : Fin S.ordinaryDimension → 𝕜) :
    Fin (mixedBoundedWParameterCount S) → 𝕜 :=
  Fin.append (fun _ : Fin 1 => W) (Fin.append (Fin.append e d) η)

def mixedBoundedWFieldParameter {𝕜 : Type*} (S : MixedSpec)
    (E : Fin S.left.count → 𝕜) (H : Fin S.right.count → 𝕜) (ξ : Fin (mixedBoundedWParameterCount S) → 𝕜) :
    Fin (mixedBoundedWFieldCount S) → 𝕜 := Fin.append (Fin.append E H) ξ

abbrev MixedBoundedWPoint (S : MixedSpec) (𝕜 : Type*) := Fin (2 + mixedBoundedWFieldCount S) → 𝕜

def mixedBoundedWPack {𝕜 : Type*} (S : MixedSpec) (t y : 𝕜)
    (E : Fin S.left.count → 𝕜) (H : Fin S.right.count → 𝕜) (ξ : Fin (mixedBoundedWParameterCount S) → 𝕜) :
    MixedBoundedWPoint S 𝕜 := Fin.append ![t, y] (mixedBoundedWFieldParameter S E H ξ)

def mixedBoundedWTime {𝕜 : Type*} (S : MixedSpec) (x : MixedBoundedWPoint S 𝕜) : 𝕜 :=
  x ((0 : Fin 2).castAdd (mixedBoundedWFieldCount S))
def mixedBoundedWState {𝕜 : Type*} (S : MixedSpec) (x : MixedBoundedWPoint S 𝕜) : 𝕜 :=
  x ((1 : Fin 2).castAdd (mixedBoundedWFieldCount S))
def mixedBoundedWFastLeft {𝕜 : Type*} (S : MixedSpec) (x : MixedBoundedWPoint S 𝕜)
    (j : Fin S.left.count) : 𝕜 := x (((j.castAdd S.right.count).castAdd (mixedBoundedWParameterCount S)).natAdd 2)
def mixedBoundedWFastRight {𝕜 : Type*} (S : MixedSpec) (x : MixedBoundedWPoint S 𝕜)
    (j : Fin S.right.count) : 𝕜 := x (((j.natAdd S.left.count).castAdd (mixedBoundedWParameterCount S)).natAdd 2)
def mixedBoundedWClock {𝕜 : Type*} (S : MixedSpec) (x : MixedBoundedWPoint S 𝕜) : 𝕜 :=
  x ((((0 : Fin 1).castAdd (S.left.count + S.right.count + S.ordinaryDimension)).natAdd
    (S.left.count + S.right.count)).natAdd 2)
def mixedBoundedWSlowLeft {𝕜 : Type*} (S : MixedSpec) (x : MixedBoundedWPoint S 𝕜)
    (j : Fin S.left.count) : 𝕜 :=
  x (((((j.castAdd S.right.count).castAdd S.ordinaryDimension).natAdd 1).natAdd
    (S.left.count + S.right.count)).natAdd 2)
def mixedBoundedWSlowRight {𝕜 : Type*} (S : MixedSpec) (x : MixedBoundedWPoint S 𝕜)
    (j : Fin S.right.count) : 𝕜 :=
  x (((((j.natAdd S.left.count).castAdd S.ordinaryDimension).natAdd 1).natAdd
    (S.left.count + S.right.count)).natAdd 2)
def mixedBoundedWOrdinary {𝕜 : Type*} (S : MixedSpec) (x : MixedBoundedWPoint S 𝕜)
    (j : Fin S.ordinaryDimension) : 𝕜 :=
  x ((((j.natAdd (S.left.count + S.right.count)).natAdd 1).natAdd
    (S.left.count + S.right.count)).natAdd 2)

def mixedBoundedWSourceArgument {𝕜 : Type*} [RCLike 𝕜] (exp : 𝕜 → 𝕜)
    (S : MixedSpec) (v : 𝕜) (pure : Bool) (x : MixedBoundedWPoint S 𝕜) :
    Fin (S.left.count + S.right.count + 1 + S.ordinaryDimension) → 𝕜 :=
  Fin.append (Fin.append (Fin.append
    (mixedBoundedWProfiles exp S.left (mixedBoundedWClock S x) (mixedBoundedWTime S x)
      (if pure then 0 else mixedBoundedWFastLeft S x) (mixedBoundedWSlowLeft S x))
    (mixedBoundedWProfiles exp S.right (mixedBoundedWClock S x) (1 - mixedBoundedWTime S x)
      (if pure then 0 else mixedBoundedWFastRight S x) (mixedBoundedWSlowRight S x)))
    (fun _ : Fin 1 => (if S.damped then exp (-mixedBoundedWClock S x * mixedBoundedWTime S x) else 1) *
      (v + mixedBoundedWState S x))) (mixedBoundedWOrdinary S x)

/-- All bounded copies remain independent in the forcing. Subtracting
the pure-profile restriction enforces the layer-zero identity everywhere.
Source: 10-terminal.tex:846–889,973–1029,1085–1105. -/
def mixedBoundedWValue (S : MixedSpec) (v : ℝ) (x : MixedBoundedWPoint S ℂ) : ℂ :=
  (if S.damped then Complex.exp (mixedBoundedWClock S x * mixedBoundedWTime S x) else 1) *
    (S.field.value (mixedBoundedWSourceArgument Complex.exp S (v : ℂ) false x) -
      S.field.value (mixedBoundedWSourceArgument Complex.exp S (v : ℂ) true x))

def mixedBoundedWDomain (S : MixedSpec) (v : ℝ) : Set (MixedBoundedWPoint S ℂ) :=
  {x | mixedBoundedWSourceArgument Complex.exp S (v : ℂ) false x ∈ S.field.domain ∧
    mixedBoundedWSourceArgument Complex.exp S (v : ℂ) true x ∈ S.field.domain}

theorem mixedBoundedWSourceArgument_pack {𝕜 : Type*} [RCLike 𝕜] (exp : 𝕜 → 𝕜)
    (S : MixedSpec) (v t y W : 𝕜) (pure : Bool) (E e : Fin S.left.count → 𝕜)
    (H d : Fin S.right.count → 𝕜) (η : Fin S.ordinaryDimension → 𝕜) :
    mixedBoundedWSourceArgument exp S v pure
      (mixedBoundedWPack S t y E H (mixedBoundedWParameter S W e d η)) =
      Fin.append (Fin.append (Fin.append
        (mixedBoundedWProfiles exp S.left W t (if pure then 0 else E) e)
        (mixedBoundedWProfiles exp S.right W (1-t) (if pure then 0 else H) d))
        (fun _ : Fin 1 => (if S.damped then exp (-W*t) else 1) * (v+y))) η := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        cases pure <;> simp [mixedBoundedWSourceArgument, mixedBoundedWProfiles, mixedBoundedWPack,
          mixedBoundedWFieldParameter, mixedBoundedWParameter, mixedBoundedWClock,
          mixedBoundedWTime, mixedBoundedWFastLeft, mixedBoundedWFastRight,
          mixedBoundedWSlowLeft, mixedBoundedWSlowRight]
    · simp [mixedBoundedWSourceArgument, mixedBoundedWPack, mixedBoundedWFieldParameter,
        mixedBoundedWParameter, mixedBoundedWState, mixedBoundedWClock, mixedBoundedWTime]
  · simp [mixedBoundedWSourceArgument, mixedBoundedWPack, mixedBoundedWFieldParameter,
      mixedBoundedWParameter, mixedBoundedWOrdinary]

end Hilbert16.RawPackets
