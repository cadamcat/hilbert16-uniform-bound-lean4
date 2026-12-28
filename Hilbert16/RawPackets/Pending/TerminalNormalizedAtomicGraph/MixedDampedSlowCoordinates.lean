import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
/-! # Independent slow coordinates for bounded-length mixed damping -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

abbrev mixedDampedParameterCount (S : MixedSpec) := 1 + (S.left.count + S.right.count + S.ordinaryDimension)

def mixedDampedParameter {𝕜 : Type*} (S : MixedSpec) (L : 𝕜)
    (e : Fin S.left.count → 𝕜) (d : Fin S.right.count → 𝕜) (η : Fin S.ordinaryDimension → 𝕜) :
    Fin (mixedDampedParameterCount S) → 𝕜 :=
  Fin.append (fun _ : Fin 1 => L) (Fin.append (Fin.append e d) η)

def mixedDampedLength {𝕜 : Type*} (S : MixedSpec) (x : Fin (2 + mixedDampedParameterCount S) → 𝕜) : 𝕜 :=
  x ((((0 : Fin 1).castAdd (S.left.count + S.right.count + S.ordinaryDimension))).natAdd 2)

def mixedDampedLeft {𝕜 : Type*} (S : MixedSpec) (x : Fin (2 + mixedDampedParameterCount S) → 𝕜)
    (j : Fin S.left.count) : 𝕜 := x ((((j.castAdd S.right.count).castAdd S.ordinaryDimension).natAdd 1).natAdd 2)

def mixedDampedRight {𝕜 : Type*} (S : MixedSpec) (x : Fin (2 + mixedDampedParameterCount S) → 𝕜)
    (j : Fin S.right.count) : 𝕜 := x ((((j.natAdd S.left.count).castAdd S.ordinaryDimension).natAdd 1).natAdd 2)

def mixedDampedOrdinary {𝕜 : Type*} (S : MixedSpec) (x : Fin (2 + mixedDampedParameterCount S) → 𝕜)
    (j : Fin S.ordinaryDimension) : 𝕜 := x (((j.natAdd (S.left.count + S.right.count)).natAdd 1).natAdd 2)

def mixedDampedTime {𝕜 : Type*} (S : MixedSpec) (x : Fin (2 + mixedDampedParameterCount S) → 𝕜) : 𝕜 :=
  x ((0 : Fin 2).castAdd (mixedDampedParameterCount S))

def mixedDampedState {𝕜 : Type*} (S : MixedSpec) (x : Fin (2 + mixedDampedParameterCount S) → 𝕜) : 𝕜 :=
  x ((1 : Fin 2).castAdd (mixedDampedParameterCount S))

def mixedDampedSourceArgument {𝕜 : Type*} [RCLike 𝕜] (exp : 𝕜 → 𝕜) (S : MixedSpec)
    (x : Fin (2 + mixedDampedParameterCount S) → 𝕜) :
    Fin (S.left.count + S.right.count + 1 + S.ordinaryDimension) → 𝕜 :=
  Fin.append (Fin.append (Fin.append
    (fun j => mixedDampedLeft S x j * exp (-(S.left.intercept j : 𝕜) * mixedDampedLength S x * mixedDampedTime S x))
    (fun j => mixedDampedRight S x j * exp (-(S.right.intercept j : 𝕜) * mixedDampedLength S x * (1 - mixedDampedTime S x))))
    (fun _ : Fin 1 => mixedDampedState S x)) (mixedDampedOrdinary S x)

/-- The bounded length and all profile and ordinary coefficients are
independent slow parameters; the divergent damping is absent.
Source: 08-mixed.tex:3–39; 10-terminal.tex:973–1029,1085–1105. -/
def mixedDampedSlowParameters {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : Space (mixedDampedParameterCount S) :=
  mixedDampedParameter S (C.layout x).1 (C.layout x).2.2.1 (C.layout x).2.2.2.1 (C.layout x).2.2.2.2.2

theorem mixedDampedSourceArgument_slow {𝕜 : Type*} [RCLike 𝕜] (exp : 𝕜 → 𝕜)
    (S : MixedSpec) (L : 𝕜) (e : Fin S.left.count → 𝕜) (d : Fin S.right.count → 𝕜)
    (η : Fin S.ordinaryDimension → 𝕜) (t z : 𝕜) :
    mixedDampedSourceArgument exp S (Fin.append ![t, z] (mixedDampedParameter S L e d η)) =
      Fin.append (Fin.append (Fin.append
        (fun j => e j * exp (-(S.left.intercept j : 𝕜) * L * t))
        (fun j => d j * exp (-(S.right.intercept j : 𝕜) * L * (1 - t)))) (fun _ : Fin 1 => z)) η := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [mixedDampedSourceArgument, mixedDampedLength, mixedDampedLeft, mixedDampedRight,
          mixedDampedTime, mixedDampedParameter]
    · simp [mixedDampedSourceArgument, mixedDampedState]
  · simp [mixedDampedSourceArgument, mixedDampedOrdinary, mixedDampedParameter]

theorem mixedDampedLength_slow {𝕜 : Type*} (S : MixedSpec) (L : 𝕜)
    (e : Fin S.left.count → 𝕜) (d : Fin S.right.count → 𝕜) (η : Fin S.ordinaryDimension → 𝕜) (t z : 𝕜) :
    mixedDampedLength S (Fin.append ![t, z] (mixedDampedParameter S L e d η)) = L := by
  simp [mixedDampedLength, mixedDampedParameter]

end Hilbert16.RawPackets
