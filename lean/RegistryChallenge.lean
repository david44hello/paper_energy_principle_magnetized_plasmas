-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# An Energy Principle for Magnetized Plasmas at Any Amplitude

The definitions of the compared theorems: the region filled by the plasma, the equilibrium, the maps that ideal motion can
reach, the potential energy, the energy of a single field line, the layers and atmospheres of Sections 3 to 5, and the
fields with the same connections, the rope and the box of Section 6. Units with `μ₀ = 1`.

Conventions.
* "Smooth up to the walls" means smooth on an open neighbourhood of the closed region.
* A region that is periodic in some directions is described by its lift to `ℝ³`, together with the group of its
  periods and one cell. A map of the plasma is described by its lift, which commutes with the periods.
-/

open scoped ContDiff ENNReal Gradient Topology
open MeasureTheory Set

noncomputable section

namespace PlasmaEnergy

/-- Physical space, with the coordinates `a 0`, `a 1`, `a 2`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Smooth up to the walls of `D`: smooth on an open neighbourhood of the set `D`. -/
def SmoothUpTo {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Set E) (f : E → F) : Prop :=
  ∃ U, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ ∞ f U

/-! ## The region -/

/-- The data of a region with walls. -/
structure Region where
  /-- The closed region, walls included. In periodic directions it is the lifted region. -/
  carrier : Set Space
  /-- The translations that identify points of the lifted region; `⊥` if nothing is periodic. -/
  periods : AddSubgroup Space
  /-- One cell of the region: every point of the region has exactly one translate in it. -/
  cell : Set Space
  /-- The walls that hold the ends of the field lines. Here the plasma cannot move. -/
  held : Set Space

/-- The conditions on the data of a region. That the cell is bounded is not included; the theorems that need it assume
it. -/
structure Region.IsRegular (G : Region) : Prop where
  isClosed : IsClosed G.carrier
  closure_interior : closure (interior G.carrier) = G.carrier
  volume_frontier : volume (frontier G.carrier) = 0
  add_mem : ∀ a ∈ G.carrier, ∀ p ∈ G.periods, a + p ∈ G.carrier
  countable_periods : (G.periods : Set Space).Countable
  measurableSet_cell : MeasurableSet G.cell
  cell_subset : G.cell ⊆ G.carrier
  existsUnique_cell : ∀ a ∈ G.carrier, ∃! p : Space, p ∈ G.periods ∧ a + p ∈ G.cell
  isClosed_held : IsClosed G.held
  held_subset : G.held ⊆ frontier G.carrier
  held_add_mem : ∀ a ∈ G.held, ∀ p ∈ G.periods, a + p ∈ G.held

/-! ## The maps of the plasma -/

/-- A one-to-one map of the closed region onto itself, smooth up to the walls, with positive Jacobian determinant,
that commutes with the periods and is the identity on the held walls. By the inverse function theorem the inverse map
is smooth near every point as well. -/
structure Region.IsPlasmaMap (G : Region) (X : Space → Space) : Prop where
  smooth : SmoothUpTo G.carrier X
  bijOn : BijOn X G.carrier G.carrier
  det_pos : ∀ a ∈ G.carrier, 0 < (fderiv ℝ X a).det
  periodic : ∀ a ∈ G.carrier, ∀ p ∈ G.periods, X (a + p) = X a + p
  held : ∀ a ∈ G.held, X a = a

/-- A family of maps of the plasma, smooth in `(t, a)` for `0 ≤ t ≤ 1`, that starts at the identity. -/
structure Region.IsMotion (G : Region) (Y : ℝ → Space → Space) : Prop where
  smooth : SmoothUpTo (Icc (0 : ℝ) 1 ×ˢ G.carrier) fun q : ℝ × Space => Y q.1 q.2
  isPlasmaMap : ∀ t ∈ Icc (0 : ℝ) 1, G.IsPlasmaMap (Y t)
  start : ∀ a ∈ G.carrier, Y 0 a = a

/-- The admissible maps: maps of the plasma that can be reached from the identity through a smooth family of such
maps, all with the same wall conditions. -/
def Region.IsAdmissible (G : Region) (X : Space → Space) : Prop :=
  G.IsPlasmaMap X ∧ ∃ Y, G.IsMotion Y ∧ ∀ a ∈ G.carrier, Y 1 a = X a

/-! ## The gas and the equilibrium -/

/-- A gas, given by its internal energy `e(V, s)` per unit mass as a function of the volume per unit mass `V = 1/ρ`
and the entropy `s`. -/
structure Gas where
  /-- The internal energy per unit mass. -/
  energy : ℝ → ℝ → ℝ

/-- The pressure `-∂e/∂V`. -/
def Gas.pressure (g : Gas) (V s : ℝ) : ℝ := -deriv (fun V' => g.energy V' s) V

/-- The internal energy is twice continuously differentiable, the pressure is positive, and the internal energy is
convex in the volume. -/
structure Gas.IsRegular (g : Gas) : Prop where
  contDiffOn : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => g.energy q.1 q.2) (Ioi 0 ×ˢ univ)
  pressure_pos : ∀ V > 0, ∀ s, 0 < g.pressure V s
  convexOn : ∀ s, ConvexOn ℝ (Ioi 0) fun V => g.energy V s

/-- An ideal gas with adiabatic index `γ > 1`: `p/ρ^γ = k(s)` depends on the entropy only, and `ρ e = p/(γ - 1)`. The
theorems assume `1 < γ` where they use this. -/
def Gas.IsIdeal (g : Gas) (γ : ℝ) : Prop :=
  ∃ k : ℝ → ℝ, (∀ s, 0 < k s) ∧ ∀ V > 0, ∀ s, g.energy V s = k s * V ^ (1 - γ) / (γ - 1)

/-- The data of a plasma at rest. -/
structure Plasma where
  /-- The region that the plasma fills. -/
  region : Region
  /-- The gas. -/
  gas : Gas
  /-- The magnetic field `B₀`. -/
  field : Space → Space
  /-- The gas pressure `p₀`. -/
  pressure : Space → ℝ
  /-- The density `ρ₀`. -/
  density : Space → ℝ
  /-- The entropy `s₀` per unit mass. -/
  entropy : Space → ℝ
  /-- The gravitational potential `Φ`. -/
  potential : Space → ℝ

namespace Plasma

variable (P : Plasma)

/-- The total pressure `P₀ = p₀ + |B₀|²/2`. -/
def totalPressure (a : Space) : ℝ := P.pressure a + ‖P.field a‖ ^ 2 / 2

/-- The forces balance in a regular region, equation (1): the functions are smooth up to the walls and periodic, the
density is positive, the field is divergence-free, and at a wall that is not held the field is tangent. The last
condition says that the field line through such a point stays in the region for a short time in both directions.
Nothing is said about the gas, so this is also the equilibrium of an incompressible fluid. Zeros of the field are
allowed. -/
structure IsBalanced : Prop where
  region_regular : P.region.IsRegular
  smooth_field : SmoothUpTo P.region.carrier P.field
  smooth_pressure : SmoothUpTo P.region.carrier P.pressure
  smooth_density : SmoothUpTo P.region.carrier P.density
  smooth_entropy : SmoothUpTo P.region.carrier P.entropy
  smooth_potential : SmoothUpTo P.region.carrier P.potential
  periodic : ∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods,
    P.field (a + p) = P.field a ∧ P.pressure (a + p) = P.pressure a ∧ P.density (a + p) = P.density a ∧
      P.entropy (a + p) = P.entropy a ∧ P.potential (a + p) = P.potential a
  density_pos : ∀ a ∈ P.region.carrier, 0 < P.density a
  divergence_free : ∀ a ∈ P.region.carrier, LinearMap.trace ℝ Space (fderiv ℝ P.field a) = 0
  force_balance : ∀ a ∈ P.region.carrier,
    ∇ P.totalPressure a - fderiv ℝ P.field a (P.field a) + P.density a • ∇ P.potential a = 0
  tangent : ∀ a ∈ frontier P.region.carrier \ P.region.held, ∃ ε > 0, ∃ c : ℝ → Space, c 0 = a ∧
    ∀ t ∈ Ioo (-ε) ε, HasDerivAt c (P.field (c t)) t ∧ c t ∈ P.region.carrier

/-- The plasma is in equilibrium: the forces balance, the gas is regular, the pressure is positive, and pressure,
density and entropy fit the gas. -/
structure IsEquilibrium : Prop extends P.IsBalanced where
  gas_regular : P.gas.IsRegular
  pressure_pos : ∀ a ∈ P.region.carrier, 0 < P.pressure a
  state : ∀ a ∈ P.region.carrier, P.pressure a = P.gas.pressure (1 / P.density a) (P.entropy a)

/-! ## The energy -/

/-- The density of the potential energy after the map `X`, per unit volume of the equilibrium. Mass, entropy and flux
are conserved, so with `J = det ∇X` and `v = (B₀ · ∇) X` it is `ρ₀ e(J/ρ₀, s₀) + ρ₀ Φ(X) + |v|²/(2J)`. -/
def energyDensity (X : Space → Space) (a : Space) : ℝ :=
  P.density a * P.gas.energy ((fderiv ℝ X a).det / P.density a) (P.entropy a)
    + P.density a * P.potential (X a) + ‖fderiv ℝ X a (P.field a)‖ ^ 2 / (2 * (fderiv ℝ X a).det)

/-- The potential energy `W[X]`, equation (3). If the cell is bounded, the energy density of an admissible map of an
equilibrium is bounded and integrable. -/
def energy (X : Space → Space) : ℝ := ∫ a in P.region.cell, P.energyDensity X a

/-- The equilibrium is an absolute minimum of the potential energy among all states that ideal motion can reach. -/
def IsMinimum : Prop := ∀ X, P.region.IsAdmissible X → P.energy id ≤ P.energy X

/-- The potential energy of an incompressible fluid, whose maps have `J = 1`. -/
def incompressibleEnergy (X : Space → Space) : ℝ :=
  ∫ a in P.region.cell, (P.density a * P.potential (X a) + ‖fderiv ℝ X a (P.field a)‖ ^ 2 / 2)

/-- The equilibrium of an incompressible fluid is an absolute minimum of the potential energy among all admissible
maps with `J = 1`. The maps between the identity and `X` need not have `J = 1`, so this class contains all states that
the ideal motion of the fluid can reach. -/
def IsIncompressibleMinimum : Prop :=
  ∀ X, P.region.IsAdmissible X → (∀ a ∈ P.region.carrier, (fderiv ℝ X a).det = 1) →
    P.incompressibleEnergy id ≤ P.incompressibleEnergy X

/-- Linear stability in the sense of the energy principle, for a region with a bounded cell all of whose walls are
held: for every displacement `ξ` that is smooth up to the walls, periodic, and zero on the walls, the energy of
`a + ε ξ(a)` is twice continuously differentiable near `ε = 0`, and its second derivative at `0` is not negative. -/
def LinearlyStable : Prop :=
  P.region.held = frontier P.region.carrier ∧ Bornology.IsBounded P.region.cell ∧
  ∀ ξ : Space → Space, SmoothUpTo P.region.carrier ξ →
    (∀ a ∈ P.region.carrier, ∀ p ∈ P.region.periods, ξ (a + p) = ξ a) → (∀ a ∈ P.region.held, ξ a = 0) →
    ContDiffAt ℝ 2 (fun ε : ℝ => P.energy fun a => a + ε • ξ a) 0 ∧
      0 ≤ iteratedDeriv 2 (fun ε : ℝ => P.energy fun a => a + ε • ξ a) 0

/-- Uniform gravity, or none: the potential is an affine function. -/
def UniformGravity : Prop := ∃ (g : Space) (m : ℝ), ∀ a ∈ P.region.carrier, P.potential a = inner ℝ g a + m

/-- The function `w(a; x, v, J)` of equation (4). -/
def w (a x v : Space) (J : ℝ) : ℝ :=
  P.density a * (P.gas.energy (J / P.density a) (P.entropy a) - P.gas.energy (1 / P.density a) (P.entropy a))
    + P.density a * (P.potential x - P.potential a) + (‖v‖ ^ 2 / J - ‖P.field a‖ ^ 2) / 2
    + P.totalPressure x * J - P.totalPressure a

/-! ## Field lines -/

/-- On `[0, T]` the curve `c` runs once along a field line, with `c' = B₀(c)`. So `T = ∫ dl/|B₀|`. The line runs
between held walls, or it closes up to a period and `T` is the time of the first return. A line that touches a held
wall on its way ends there, and a new line begins; such a point is fixed by all maps of the plasma. -/
structure IsLine (c : ℝ → Space) (T : ℝ) : Prop where
  pos : 0 < T
  mem : ∀ t ∈ Icc 0 T, c t ∈ P.region.carrier
  hasDerivWithinAt : ∀ t ∈ Icc 0 T, HasDerivWithinAt c (P.field (c t)) (Icc 0 T) t
  inner_notMem_held : ∀ t ∈ Ioo 0 T, c t ∉ P.region.held
  ends : (c 0 ∈ P.region.held ∧ c T ∈ P.region.held) ∨
    (c 0 ∉ P.region.held ∧ c T - c 0 ∈ P.region.periods ∧ ∀ t ∈ Ioo 0 T, c t - c 0 ∉ P.region.periods)

/-- A function is piecewise smooth on `[0, T]` if on either side of every point of the interval it agrees near this
point with a smooth function. By compactness there are finitely many pieces. -/
def _root_.PlasmaEnergy.PiecewiseSmooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ)
    (f : ℝ → F) : Prop :=
  (∀ t ∈ Ico 0 T, ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ ∀ᶠ r in nhdsWithin t (Ioi t), f r = g r) ∧
    ∀ t ∈ Ioc 0 T, ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ ∀ᶠ r in nhdsWithin t (Iio t), f r = g r

/-- The admitted curves `x` and functions `J` for the line `c` on `[0, T]`. The curve is piecewise smooth and can be
deformed into the line inside the closed region, with fixed ends if the line ends on held walls, and through curves
that close up to the same period if the line closes. The function `J` is positive, piecewise smooth, bounded, and
bounded away from zero. -/
structure IsCompetitor (c : ℝ → Space) (T : ℝ) (x : ℝ → Space) (J : ℝ → ℝ) : Prop where
  deform : ∃ H : ℝ → ℝ → Space, ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Icc 0 1 ×ˢ Icc 0 T) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, H r t ∈ P.region.carrier) ∧
    (∀ t ∈ Icc 0 T, H 0 t = c t ∧ H 1 t = x t) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, H r T - H r 0 = c T - c 0 ∧ (c 0 ∈ P.region.held → H r 0 = c 0)
  smooth_curve : PiecewiseSmooth T x
  smooth_jacobian : PiecewiseSmooth T J
  bounds : ∃ m > 0, ∃ M, ∀ t ∈ Icc 0 T, m ≤ J t ∧ J t ≤ M

/-- The energy `F_C[x, J]` of the line `c` on `[0, T]`, equation (5). With `dt = dl/|B₀|` the vector `|B₀| dx/dl` is
the derivative of `x`. -/
def lineEnergy (c : ℝ → Space) (T : ℝ) (x : ℝ → Space) (J : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, P.w (c t) (x t) (deriv x t) (J t)

/-- Almost every point of the region lies on a field line that closes or runs between held walls. -/
def LinesClose : Prop :=
  ∀ᵐ a ∂volume.restrict P.region.carrier, ∃ c T, P.IsLine c T ∧ a ∈ c '' Icc 0 T

/-- No admitted curve lowers the energy of any single line. -/
def LineStable : Prop :=
  ∀ c T, P.IsLine c T → ∀ x J, P.IsCompetitor c T x J → 0 ≤ P.lineEnergy c T x J

/-- For the line through `a`, the largest energy `sup (-F_C)` that it can release, divided by its `T`. Since
`da = dΨ dt` along a thin bundle of lines with flux `dΨ`, the upper integral of this function over a cell is the upper
integral `∫ sup (-F_C) dΨ`. -/
def lineRelease (a : Space) : ℝ≥0∞ :=
  ⨆ (c : ℝ → Space) (T : ℝ) (_ : P.IsLine c T ∧ a ∈ c '' Icc 0 T) (x : ℝ → Space) (J : ℝ → ℝ)
    (_ : P.IsCompetitor c T x J), ENNReal.ofReal (-P.lineEnergy c T x J / T)

end Plasma

/-- The upper integral over `s`: the infimum of the integrals of the measurable functions above `f`. -/
def upperIntegral (s : Set Space) (f : Space → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (g : Space → ℝ≥0∞) (_ : Measurable g ∧ ∀ a ∈ s, f a ≤ g a), ∫⁻ a in s, g a

/-! ## Layers between two plates -/

/-- The two plates `a 2 = 0` and `a 2 = H`. -/
def plates (H : ℝ) : Set Space := {a | a 2 = 0 ∨ a 2 = H}

/-- The layer `0 ≤ a 2 ≤ H`, periodic with the periods `L₀` and `L₁` in the two horizontal directions, for positive
`L₀`, `L₁`, `H`. -/
def layer (L₀ L₁ H : ℝ) (held : Set Space) : Region where
  carrier := {a | 0 ≤ a 2 ∧ a 2 ≤ H}
  periods := AddSubgroup.closure {!₂[L₀, 0, 0], !₂[0, L₁, 0]}
  cell := {a | (0 ≤ a 0 ∧ a 0 < L₀) ∧ (0 ≤ a 1 ∧ a 1 < L₁) ∧ 0 ≤ a 2 ∧ a 2 ≤ H}
  held := held

/-- The function depends on the height `a 2` only. -/
def HeightOnly (D : Set Space) (f : Space → ℝ) : Prop := ∀ a ∈ D, ∀ b ∈ D, a 2 = b 2 → f a = f b

/-- A vertical field, directed upwards, in the layer of height `H` with the horizontal periods `L₀`, `L₁` between two
plates that hold the field lines; total pressure, density and potential depend on the height only. -/
structure Plasma.IsVertical (P : Plasma) (L₀ L₁ H : ℝ) : Prop where
  region_eq : P.region = layer L₀ L₁ H (plates H)
  field_eq : ∀ a ∈ P.region.carrier, P.field a 0 = 0 ∧ P.field a 1 = 0 ∧ 0 < P.field a 2
  totalPressure : HeightOnly P.region.carrier P.totalPressure
  density : HeightOnly P.region.carrier P.density
  potential : HeightOnly P.region.carrier P.potential

/-- A horizontal field in the direction of the first axis, in the layer of height `H` with the horizontal periods
`L₀`, `L₁` between two plates; total pressure, density and potential depend on the height only. The lines close after
the period `L₀`, and nothing is held. -/
structure Plasma.IsHorizontal (P : Plasma) (L₀ L₁ H : ℝ) : Prop where
  region_eq : P.region = layer L₀ L₁ H ∅
  field_eq : ∀ a ∈ P.region.carrier, 0 < P.field a 0 ∧ P.field a 1 = 0 ∧ P.field a 2 = 0
  totalPressure : HeightOnly P.region.carrier P.totalPressure
  density : HeightOnly P.region.carrier P.density
  potential : HeightOnly P.region.carrier P.potential

/-- A layer of height `H` in constant gravity `gr`, whose entropy `s`, pressure `p`, density `ρ` and field `b` depend
on the height only. Nothing is held, so in an equilibrium `b` is horizontal at the plates. -/
def stratified (g : Gas) (s p ρ : ℝ → ℝ) (b : ℝ → Space) (gr H L₀ L₁ : ℝ) : Plasma where
  region := layer L₀ L₁ H ∅
  gas := g
  field := fun a => b (a 2)
  pressure := fun a => p (a 2)
  density := fun a => ρ (a 2)
  entropy := fun a => s (a 2)
  potential := fun a => gr * a 2

/-- The pressure `p_a(z)` of equation (8): gas from the height `a` that has been moved to the height `z` along its own
isentropic hydrostatic profile. For `γ > 1` and `p a > 0`. -/
def movedPressure (γ gr : ℝ) (p ρ : ℝ → ℝ) (a z : ℝ) : ℝ :=
  p a * (max 0 (1 - (γ - 1) / γ * (ρ a * gr * (z - a) / p a))) ^ (γ / (γ - 1))

/-- The isothermal atmosphere, for `β`, `p₁`, `ρ₁ > 0`: pressure and density fall as `exp (-z)`, and `β = B₀²/(2 p₀)`
is constant. The field has the direction of the first axis. The gravity follows from the balance of forces. -/
def isothermal (g : Gas) (s : ℝ → ℝ) (β p₁ ρ₁ H L₀ L₁ : ℝ) : Plasma :=
  stratified g s (fun z => p₁ * Real.exp (-z)) (fun z => ρ₁ * Real.exp (-z))
    (fun z => !₂[√(2 * β * p₁) * Real.exp (-z / 2), 0, 0]) ((1 + β) * p₁ / ρ₁) H L₀ L₁

/-- The function `U(h)` of Corollary 6, for `γ > 1`, `β > 0` and `h ≤ log ((1 + β)/β)`. -/
def isothermalU (γ β h : ℝ) : ℝ :=
  γ / (γ - 1) * (((1 + β) * Real.exp (-h) - β) ^ ((γ - 1) / γ) - 1) + (1 + β) * h

/-- The layer of Propositions 8 and 10, with the horizontal periods `L₀`, `L₁`: density `1`, pressure `21 - 20 z`,
constant gravity `20`, a uniform vertical field `B`, height `1`, and field lines held by both plates. The gas and its
entropy `s` are free; the theorems ask that they fit the pressure. -/
def convectionLayer (g : Gas) (s : Space → ℝ) (B L₀ L₁ : ℝ) : Plasma where
  region := layer L₀ L₁ 1 (plates 1)
  gas := g
  field := fun _ => !₂[0, 0, B]
  pressure := fun a => 21 - 20 * a 2
  density := fun _ => 1
  entropy := s
  potential := fun a => 20 * a 2

/-! ## The atmosphere without an upper plate -/

/-- The region above the plate `a 2 = 0`, periodic with the periods `L₀` and `L₁` in the two horizontal directions,
for positive `L₀` and `L₁`. Nothing is held. The cell is not bounded. -/
def halfSpace (L₀ L₁ : ℝ) : Region where
  carrier := {a | 0 ≤ a 2}
  periods := AddSubgroup.closure {!₂[L₀, 0, 0], !₂[0, L₁, 0]}
  cell := {a | (0 ≤ a 0 ∧ a 0 < L₀) ∧ (0 ≤ a 1 ∧ a 1 < L₁) ∧ 0 ≤ a 2}
  held := ∅

/-- The isothermal atmosphere of Corollary 6 without an upper plate, for `b`, `p₁`, `ρ₁ > 0`: pressure and density
fall as `exp (-z)`, the ratio `b = B₀²/(2 p₀)` is constant, and the field has the direction of the first axis. -/
def openAtmosphere (g : Gas) (s : ℝ → ℝ) (b p₁ ρ₁ L₀ L₁ : ℝ) : Plasma :=
  { isothermal g s b p₁ ρ₁ 1 L₀ L₁ with region := halfSpace L₀ L₁ }

/-- The motion does not move the points above some height. So the energy densities of the atmosphere before and after
the motion agree above this height, where they fall like `z exp (-z)`, and both energies are finite. -/
def IsIdentityAbove (Y : ℝ → Space → Space) : Prop :=
  ∃ H : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Space, H ≤ a 2 → Y t a = a

/-! The functions of Proposition 7, for `γ > 1`, `b > 0` and `c > c_*`. -/

/-- The number `c_* = b - (1 + b)/γ log (1 + b)`. -/
def drainThreshold (γ b : ℝ) : ℝ := b - (1 + b) / γ * Real.log (1 + b)

/-- The function `p_c(Z) = [1 + c - κ (1 + b) Z]_+^(1/κ)` with `κ = (γ - 1)/γ`: the pressure of the gas in the two
legs, in units of the pressure on the original line, at the height `Z` above this line. -/
def drainPressure (γ b c Z : ℝ) : ℝ := (max 0 (1 + c - (γ - 1) / γ * (1 + b) * Z)) ^ (γ / (γ - 1))

/-- The function `β(Z) = (1 + b) exp (-Z) - p_c(Z)`. -/
def drainField (γ b c Z : ℝ) : ℝ := (1 + b) * Real.exp (-Z) - drainPressure γ b c Z

/-- The largest zero `Z₁` of the function `β`, for `c > c_*`. -/
def drainFoot (γ b c : ℝ) : ℝ := sSup {Z | drainField γ b c Z = 0}

/-- The length `𝓛(c)` of equation (16), for `c > c_*`. -/
def drainLength (γ b c : ℝ) : ℝ :=
  2 * √b * ∫ Z in Ioi (drainFoot γ b c), drainPressure γ b c Z ^ (1 / γ) * drainField γ b c Z ^ (-(1 / 2) : ℝ)

/-- The energy `F(c)` of equation (16), for `c > c_*`. -/
def drainEnergy (γ b c : ℝ) : ℝ :=
  (c / ((γ - 1) / γ) - 2 * b) * drainLength γ b c +
    4 * √b * ∫ Z in Ioi (drainFoot γ b c), drainField γ b c Z ^ (1 / 2 : ℝ)

/-! ## The wall of a region -/

/-- Near the point `p` of its wall the region `D` is the set `g ≤ 0`, where `g` is continuously differentiable near
`p` and its derivative at `p` is not zero. So the wall is a continuously differentiable surface near `p`, and the
derivative of `g` at `p` measures the component along the outer normal up to a positive factor. -/
def IsWallFunction (D : Set Space) (p : Space) (g : Space → ℝ) : Prop :=
  ContDiffAt ℝ 1 g p ∧ g p = 0 ∧ fderiv ℝ g p ≠ 0 ∧ ∀ᶠ x in 𝓝 p, x ∈ D ↔ g x ≤ 0

/-- The wall of `D` is a continuously differentiable surface, except at the points of countably many continuously
differentiable curves: the edges and corners. -/
def HasPiecewiseSmoothWall (D : Set Space) : Prop :=
  ∃ edge : ℕ → ℝ → Space, (∀ k, ContDiff ℝ 1 (edge k)) ∧
    ∀ p ∈ frontier D, (∃ g, IsWallFunction D p g) ∨ ∃ k, p ∈ range (edge k)

/-! ## Shortest lines and fields with the same connections -/

/-- The length of the curve `x` on `[0, T]`, measured by `∫ |F| dl`. -/
def fieldLength (F : Space → Space) (x : ℝ → Space) (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, ‖F (x t)‖ * ‖deriv x t‖

/-- The curves `c` and `x` on `[0, T]` have the same ends, and `x` can be deformed into `c` inside `D` with fixed
ends. -/
def CanDeform (D : Set Space) (T : ℝ) (c x : ℝ → Space) : Prop :=
  ∃ H : ℝ → ℝ → Space, ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Icc 0 1 ×ˢ Icc 0 T) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, H r t ∈ D) ∧ (∀ t ∈ Icc 0 T, H 0 t = c t ∧ H 1 t = x t) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, H r 0 = c 0 ∧ H r T = c T

namespace Plasma

variable (P : Plasma)

/-- The curve `c` on `[0, T]` is a field line that runs from wall to wall: both ends lie on walls that hold the field
lines. -/
def IsTiedLine (c : ℝ → Space) (T : ℝ) : Prop := P.IsLine c T ∧ c 0 ∈ P.region.held ∧ c T ∈ P.region.held

/-- The curve `c` on `[0, T]` is a shortest curve in the closed region between its two ends, for the length
`∫ |B₀| dl`, among the piecewise smooth curves that can be deformed into it. -/
def IsShortest (c : ℝ → Space) (T : ℝ) : Prop :=
  ∀ x, PiecewiseSmooth T x → CanDeform P.region.carrier T c x → fieldLength P.field c T ≤ fieldLength P.field x T

/-- The field `B` has the same connections as the field `B₀` of the plasma: it is smooth up to the walls and
divergence-free, it has the same normal component at every point where the wall is a differentiable surface, and it
connects the same footpoints. The last condition says: for almost every point `a` of the region, if a line of `B₀`
runs through `a` from the footpoint `c 0` to the footpoint `c T`, then a line of `B` runs from `c 0` to `c T` as well,
along a path that can be deformed into the line of `B₀` inside the region. Both paths are compared after a change of
their parameters to `[0, 1]`. -/
structure HasSameConnections (B : Space → Space) : Prop where
  smooth : SmoothUpTo P.region.carrier B
  divergence_free : ∀ a ∈ P.region.carrier, LinearMap.trace ℝ Space (fderiv ℝ B a) = 0
  normal : ∀ p ∈ frontier P.region.carrier, ∀ g, IsWallFunction P.region.carrier p g →
    fderiv ℝ g p (B p) = fderiv ℝ g p (P.field p)
  connects : ∀ᵐ a ∂volume.restrict P.region.carrier, ∀ c T, P.IsTiedLine c T → a ∈ c '' Icc 0 T →
    ∃ c' T', ({P with field := B} : Plasma).IsTiedLine c' T' ∧
      CanDeform P.region.carrier 1 (fun r => c (r * T)) fun r => c' (r * T')

/-- The field has the least energy among all fields with the same connections. -/
def IsLeastField : Prop :=
  ∀ B, P.HasSameConnections B → ∫ a in P.region.carrier, ‖P.field a‖ ^ 2 ≤ ∫ a in P.region.carrier, ‖B a‖ ^ 2

/-- The gas pressure is uniform and there is no gravity. If the forces balance, the field is then force-free,
`(∇ × B₀) × B₀ = 0`. -/
def IsForceFree : Prop :=
  (∀ a ∈ P.region.carrier, ∀ b ∈ P.region.carrier, P.pressure a = P.pressure b) ∧
  ∀ a ∈ P.region.carrier, ∀ b ∈ P.region.carrier, P.potential a = P.potential b

end Plasma

/-! ## The rope -/

/-- The closed cylinder of radius `R > 0` and length `L > 0` around the third axis. Its two ends hold the field lines.
-/
def cylinder (R L : ℝ) : Region where
  carrier := {a | a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L}
  periods := ⊥
  cell := {a | a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a 2 ∧ a 2 ≤ L}
  held := {a | a 0 ^ 2 + a 1 ^ 2 ≤ R ^ 2 ∧ (a 2 = 0 ∨ a 2 = L)}

/-- The distance from the third axis. -/
def axisDist (a : Space) : ℝ := √(a 0 ^ 2 + a 1 ^ 2)

/-- The field of a rope: the component along the axis is `b r`, and the component around the axis is `r Q(r) b(r)`, so
that the line at the radius `r` turns by the angle `L Q(r)` in a cylinder of length `L`. -/
def ropeField (Q b : ℝ → ℝ) (a : Space) : Space :=
  !₂[-(a 1 * (Q (axisDist a) * b (axisDist a))), a 0 * (Q (axisDist a) * b (axisDist a)), b (axisDist a)]

/-- The plasma is a rope in the cylinder of radius `R` and length `L`, equation (39), with a positive component along
the axis. The value `Q 0` has no influence on the field. If `|Q|` does not increase on `[0, R]`, it is at least the
limit of `|Q r|` for `r → 0`. -/
structure Plasma.IsRope (P : Plasma) (R L : ℝ) (Q b : ℝ → ℝ) : Prop where
  region_eq : P.region = cylinder R L
  field_eq : ∀ a ∈ P.region.carrier, P.field a = ropeField Q b a
  pos : ∀ r ∈ Icc 0 R, 0 < b r

/-- The axial component of the field of Gold and Hoyle, equation (40), whose twist `Q = q` is uniform. -/
def goldHoyle (Bc q r : ℝ) : ℝ := Bc / (1 + q ^ 2 * r ^ 2)

/-! ## The curl, the magnetic energy, and the box of Proposition 18 -/

/-- The curl of a vector field on space. -/
def curl (F : Space → Space) (a : Space) : Space :=
  !₂[fderiv ℝ F a (EuclideanSpace.single 1 1) 2 - fderiv ℝ F a (EuclideanSpace.single 2 1) 1,
    fderiv ℝ F a (EuclideanSpace.single 2 1) 0 - fderiv ℝ F a (EuclideanSpace.single 0 1) 2,
    fderiv ℝ F a (EuclideanSpace.single 0 1) 1 - fderiv ℝ F a (EuclideanSpace.single 1 1) 0]

/-- The vector product. -/
def cross (u v : Space) : Space :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The magnetic energy after the map `X`: the last term of the potential energy. -/
def Plasma.magneticEnergy (P : Plasma) (X : Space → Space) : ℝ :=
  ∫ a in P.region.cell, ‖fderiv ℝ X a (P.field a)‖ ^ 2 / (2 * (fderiv ℝ X a).det)

/-- The box of Proposition 18, `0 ≤ x ≤ 2π`, `-π ≤ y ≤ π`, `0 ≤ z ≤ π`. -/
def boxSet : Set Space :=
  {a | (0 ≤ a 0 ∧ a 0 ≤ 2 * Real.pi) ∧ (-Real.pi ≤ a 1 ∧ a 1 ≤ Real.pi) ∧ 0 ≤ a 2 ∧ a 2 ≤ Real.pi}

/-- The box as a region. The walls `z = 0` and `z = π` are free, the other four walls hold the ends of the field
lines. -/
def testBox : Region where
  carrier := boxSet
  periods := ⊥
  cell := boxSet
  held := {a | a ∈ boxSet ∧ (a 0 = 0 ∨ a 0 = 2 * Real.pi ∨ a 1 = -Real.pi ∨ a 1 = Real.pi)}

/-- The function `ψ`. -/
def testPsi (a : Space) : ℝ :=
  Real.cos (√2 * (a 2 - Real.pi / 2)) + 1 / 2 * Real.cos (a 1) * Real.sin (a 2)

/-- The field `B₀ = (√2 ψ, ∂ψ/∂z, -∂ψ/∂y)`. -/
def testField (a : Space) : Space :=
  !₂[√2 * testPsi a, fderiv ℝ testPsi a (EuclideanSpace.single 2 1), -fderiv ℝ testPsi a (EuclideanSpace.single 1 1)]

/-- The plasma fills the box with this field, the gas pressure is uniform, and there is no gravity. -/
structure Plasma.IsTestBox (P : Plasma) : Prop where
  region_eq : P.region = testBox
  field_eq : ∀ a ∈ P.region.carrier, P.field a = testField a
  forceFree : P.IsForceFree

/-! ## The compared theorems -/

open Filter

section
variable {P : Plasma}

/-- **Equation (6).** Let a plasma be in equilibrium in a region with a bounded cell, and let almost every point lie
on a field line that closes or ends on held walls. For every admissible map `X` the change of the energy is the sum of
the energies `F_C[X|_C, J|_C]` of the single lines, `W[X] - W[id] = ∫ F_C dΨ = ∫ (F_C/T) da`: the integrand `f` has
the value `F_C/T` at every point between the ends of a line `c` with the time `T`. -/
theorem energy_sub_eq_sum_lines (hP : P.IsEquilibrium) (hb : Bornology.IsBounded P.region.cell) (hL : P.LinesClose)
    {X : Space → Space} (hX : P.region.IsAdmissible X) :
    ∃ f : Space → ℝ, IntegrableOn f P.region.cell ∧
      (∀ c T, P.IsLine c T → ∀ t ∈ Ioo 0 T,
        f (c t) = P.lineEnergy c T (fun r => X (c r)) (fun r => (fderiv ℝ X (c r)).det) / T) ∧
      P.energy X - P.energy id = ∫ a in P.region.cell, f a := by sorry

/-- **Theorem 2**, first part. Let a plasma be in equilibrium in a region with a bounded cell. If almost every point
lies on a field line that closes or ends on held walls, and no admitted curve lowers the energy of a single line, then
the equilibrium is an absolute minimum. -/
theorem isMinimum_of_lineStable (hP : P.IsEquilibrium) (hb : Bornology.IsBounded P.region.cell)
    (hL : P.LinesClose) (hS : P.LineStable) : P.IsMinimum := by sorry

/-- **Theorem 2**, second part. Let a plasma be in equilibrium in a region with a bounded cell. If almost every point
lies on a field line that closes or ends on held walls, the energy that an admissible map can release is at most the
upper integral `∫ sup (-F_C) dΨ`. -/
theorem energy_release_le (hP : P.IsEquilibrium) (hb : Bornology.IsBounded P.region.cell)
    (hL : P.LinesClose) {X : Space → Space} (hX : P.region.IsAdmissible X) :
    ENNReal.ofReal (P.energy id - P.energy X) ≤ upperIntegral P.region.cell P.lineRelease := by sorry

/-- **Theorem 3.** Let a plasma be in equilibrium between two plates, with a vertical field, directed upwards, that
the plates hold or with a horizontal field in the direction of the first axis, for positive height and periods, and
let total pressure, density and potential depend on the height only. The equilibrium is an absolute minimum if and
only if no admitted curve lowers the energy of a single line. If one does, states of lower energy can be reached
through admissible states whose energy exceeds that of the equilibrium by as little as we like. -/
theorem straight_field_criterion {L₀ L₁ H : ℝ} (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hH : 0 < H) (hP : P.IsEquilibrium)
    (hF : P.IsVertical L₀ L₁ H ∨ P.IsHorizontal L₀ L₁ H) :
    (P.IsMinimum ↔ P.LineStable) ∧
      (¬P.LineStable → ∀ ε > 0, ∃ Y, P.region.IsMotion Y ∧ P.energy (Y 1) < P.energy id ∧
        ∀ t ∈ Icc (0 : ℝ) 1, P.energy (Y t) ≤ P.energy id + ε) := by sorry

end

/-- **Theorem 4 (a).** Let an ideal gas with `γ > 1` be in equilibrium in constant gravity that points downwards
(`gr > 0`) and in a horizontal field, whose strength and direction may change with height. If
`p_a(z) + B₀(a)²/2 ≤ P₀(z)` for all heights `a`, `z`, the layer is an absolute minimum for all periods. -/
theorem stratified_isMinimum {g : Gas} {s p ρ : ℝ → ℝ} {b : ℝ → Space} {γ gr H L₀ L₁ : ℝ} (h₀ : 0 < L₀)
    (h₁ : 0 < L₁) (hH : 0 < H) (hγ : 1 < γ) (hgr : 0 < gr) (hg : g.IsIdeal γ)
    (hP : (stratified g s p ρ b gr H L₀ L₁).IsEquilibrium) (hb : ∀ z ∈ Icc 0 H, b z 2 = 0)
    (hG : ∀ a ∈ Icc 0 H, ∀ z ∈ Icc 0 H, movedPressure γ gr p ρ a z + ‖b a‖ ^ 2 / 2 ≤ p z + ‖b z‖ ^ 2 / 2) :
    (stratified g s p ρ b gr H L₀ L₁).IsMinimum := by sorry

/-- **Theorem 4 (b).** Let an ideal gas with `γ > 1` be in equilibrium in constant gravity that points downwards
(`gr > 0`) and in a field in the direction of the first axis. If `p_a(z) + B₀(a)²/2 ≤ P₀(z)` fails for some pair of
heights, then for every sufficiently long period along the field there are admissible states of lower energy,
whatever the other period is. -/
theorem stratified_exists_lower {g : Gas} {s p ρ : ℝ → ℝ} {b : ℝ → Space} {γ gr H : ℝ} (hH : 0 < H) (hγ : 1 < γ)
    (hgr : 0 < gr) (hg : g.IsIdeal γ)
    (hP : ∀ L₀ > 0, ∀ L₁ > 0, (stratified g s p ρ b gr H L₀ L₁).IsEquilibrium)
    (hb : ∀ z ∈ Icc 0 H, 0 < b z 0 ∧ b z 1 = 0 ∧ b z 2 = 0)
    (hG : ∃ a ∈ Icc 0 H, ∃ z ∈ Icc 0 H, p z + ‖b z‖ ^ 2 / 2 < movedPressure γ gr p ρ a z + ‖b a‖ ^ 2 / 2) :
    ∃ L > 0, ∀ L₀ ≥ L, ∀ L₁ > 0, ∃ X, (stratified g s p ρ b gr H L₀ L₁).region.IsAdmissible X ∧
      (stratified g s p ρ b gr H L₀ L₁).energy X < (stratified g s p ρ b gr H L₀ L₁).energy id := by sorry

/-- **Corollary 6.** The isothermal atmosphere of thickness `H > 0` in a field of one direction, for an ideal gas with
`γ > 1` and `β`, `p₁`, `ρ₁ > 0`. The entropy `s` is any function for which the layer is an equilibrium. With
`T = log ((1 + β)/β)`, `c = (1 + β) T` and `γ₊ = c/(c - 1)` one has `c > 1` and `γ₊ > 1 + β`, and the layer is an
absolute minimum for all periods if and only if `H ≤ H_c`, where `H_c = 0` if `γ ≤ 1 + β`, `H_c` is the only zero of
`U` in `(0, T)` if `1 + β < γ < γ₊`, and `H_c = T` if `γ ≥ γ₊`. -/
theorem isothermal_isMinimum_iff {g : Gas} {s : ℝ → ℝ} {γ β p₁ ρ₁ T c H : ℝ} (hγ : 1 < γ) (hβ : 0 < β) (hp : 0 < p₁)
    (hρ : 0 < ρ₁) (hg : g.IsIdeal γ) (hH : 0 < H)
    (hP : ∀ L₀ > 0, ∀ L₁ > 0, (isothermal g s β p₁ ρ₁ H L₀ L₁).IsEquilibrium)
    (hT : T = Real.log ((1 + β) / β)) (hc : c = (1 + β) * T) :
    1 < c ∧ 1 + β < c / (c - 1) ∧
    (γ ≤ 1 + β → ¬∀ L₀ > 0, ∀ L₁ > 0, (isothermal g s β p₁ ρ₁ H L₀ L₁).IsMinimum) ∧
    (1 + β < γ → γ < c / (c - 1) → ∃ Hc ∈ Ioo 0 T, (∀ h ∈ Ioo 0 T, isothermalU γ β h = 0 ↔ h = Hc) ∧
      ((∀ L₀ > 0, ∀ L₁ > 0, (isothermal g s β p₁ ρ₁ H L₀ L₁).IsMinimum) ↔ H ≤ Hc)) ∧
    (c / (c - 1) ≤ γ → ((∀ L₀ > 0, ∀ L₁ > 0, (isothermal g s β p₁ ρ₁ H L₀ L₁).IsMinimum) ↔ H ≤ T)) := by sorry

/-- **Section 4**, linear stability of the isothermal atmosphere of thickness `H > 0` for an ideal gas with
`γ ≥ 1 + β` and `β`, `p₁`, `ρ₁ > 0`. For all horizontal periods and for every displacement `ξ` that is smooth up to
the plates, periodic, and horizontal at the plates, the energy of `a + ε ξ(a)` is twice continuously differentiable
near `ε = 0`, and its second derivative at `0` is not negative. The entropy `s` is any function for which the layer is
an equilibrium. -/
theorem isothermal_linearlyStable {g : Gas} {s : ℝ → ℝ} {γ β p₁ ρ₁ H L₀ L₁ : ℝ} (hβ : 0 < β) (hγ : 1 + β ≤ γ) (hp : 0 < p₁)
    (hρ : 0 < ρ₁) (hg : g.IsIdeal γ) (hH : 0 < H) (h₀ : 0 < L₀) (h₁ : 0 < L₁)
    (hP : (isothermal g s β p₁ ρ₁ H L₀ L₁).IsEquilibrium) {ξ : Space → Space}
    (hξ : SmoothUpTo (layer L₀ L₁ H ∅).carrier ξ)
    (hper : ∀ a ∈ (layer L₀ L₁ H ∅).carrier, ∀ p ∈ (layer L₀ L₁ H ∅).periods, ξ (a + p) = ξ a)
    (hw : ∀ a ∈ plates H, ξ a 2 = 0) :
    ContDiffAt ℝ 2 (fun ε : ℝ => (isothermal g s β p₁ ρ₁ H L₀ L₁).energy fun a => a + ε • ξ a) 0 ∧
      0 ≤ iteratedDeriv 2 (fun ε : ℝ => (isothermal g s β p₁ ρ₁ H L₀ L₁).energy fun a => a + ε • ξ a) 0 := by sorry

/-- **Proposition 7**, the functions, for `γ > 1` and `b > 0`. For `c > c_*` the number `drainFoot` is the largest
zero of the function `β`, `β` is positive above it, and the two integrals of equation (16) converge. The length `𝓛(c)`
decreases strictly with `c`, from infinity at `c_*`, and `F(c)` has exactly one zero. -/
theorem drain_functions {γ b : ℝ} (hγ : 1 < γ) (hb : 0 < b) :
    (∀ c > drainThreshold γ b, IsGreatest {Z | drainField γ b c Z = 0} (drainFoot γ b c) ∧
      (∀ Z > drainFoot γ b c, 0 < drainField γ b c Z) ∧
      IntegrableOn (fun Z => drainPressure γ b c Z ^ (1 / γ) * drainField γ b c Z ^ (-(1 / 2) : ℝ))
        (Ioi (drainFoot γ b c)) ∧
      IntegrableOn (fun Z => drainField γ b c Z ^ (1 / 2 : ℝ)) (Ioi (drainFoot γ b c))) ∧
    StrictAntiOn (drainLength γ b) (Ioi (drainThreshold γ b)) ∧
    Tendsto (drainLength γ b) (𝓝[>] (drainThreshold γ b)) atTop ∧
    ∃! c, drainThreshold γ b < c ∧ drainEnergy γ b c = 0 := by sorry

/-- **Proposition 7**, the states of lower energy. Let an ideal gas with `γ > 1` be in equilibrium in the atmosphere
without an upper plate, for `b`, `p₁`, `ρ₁`, `L₁ > 0`. Let `c₀ > c_*` be the zero of `F` and `L_* = 𝓛(c₀)`. If the
period `L₀` of the field lines is larger than `L_*`, there is a motion of the atmosphere that does not move the points
above some height and leads to a state of lower energy. The paper starts from a line more than `log (1 + b)/(γ - 1)`
above the plate. The atmosphere contains lines at every height, so the statement does not name this condition. -/
theorem openAtmosphere_exists_lower {g : Gas} {s : ℝ → ℝ} {γ b p₁ ρ₁ c₀ L₀ L₁ : ℝ} (hγ : 1 < γ) (hb : 0 < b)
    (hp : 0 < p₁) (hρ : 0 < ρ₁) (hg : g.IsIdeal γ) (hc : drainThreshold γ b < c₀) (h0 : drainEnergy γ b c₀ = 0)
    (hL : drainLength γ b c₀ < L₀) (hL₁ : 0 < L₁) (hP : (openAtmosphere g s b p₁ ρ₁ L₀ L₁).IsEquilibrium) :
    ∃ Y, (openAtmosphere g s b p₁ ρ₁ L₀ L₁).region.IsMotion Y ∧ IsIdentityAbove Y ∧
      (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energy (Y 1) < (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energy id := by sorry

/-- **Proposition 7**, last sentence: for every `γ > 1` and `b > 0` there is a length such that for every longer
period `L₀` of the field lines a motion leads from the atmosphere of the theorem above, in equilibrium with an ideal
gas, to a state of lower energy. The length depends on `γ` and `b` only. The motion does not move the points above
some height. -/
theorem openAtmosphere_long_lines {γ b : ℝ} (hγ : 1 < γ) (hb : 0 < b) : ∃ Lmin > 0, ∀ L₀ > Lmin, ∀ L₁ > 0,
    ∀ (g : Gas) (s : ℝ → ℝ), ∀ p₁ > 0, ∀ ρ₁ > 0, g.IsIdeal γ → (openAtmosphere g s b p₁ ρ₁ L₀ L₁).IsEquilibrium →
    ∃ Y, (openAtmosphere g s b p₁ ρ₁ L₀ L₁).region.IsMotion Y ∧ IsIdentityAbove Y ∧
      (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energy (Y 1) < (openAtmosphere g s b p₁ ρ₁ L₀ L₁).energy id := by sorry

/-- **Proposition 8**, linear stability. If `B² ≥ 47/20`, the layer in equilibrium with an ideal gas, `γ = 5/3`, is
linearly stable for all horizontal periods, so against displacements of every wavelength. The entropy `s` is any
function for which the layer is an equilibrium. -/
theorem convectionLayer_linearlyStable {g : Gas} (hg : g.IsIdeal (5 / 3)) {s : Space → ℝ} {B L₀ L₁ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hP : (convectionLayer g s B L₀ L₁).IsEquilibrium) (hB : 47 / 20 ≤ B ^ 2) :
    (convectionLayer g s B L₀ L₁).LinearlyStable := by sorry

/-- **Proposition 8**, lower states. If `B² ≤ 141/40`, the layer in equilibrium with an ideal gas, `γ = 5/3`, has
admissible states whose energy is lower than that of the equilibrium, for all horizontal periods. The entropy `s` is
any function for which the layer is an equilibrium. Here `141/40` is `3/2` times the value `47/20` of the first part.
-/
theorem convectionLayer_exists_lower {g : Gas} (hg : g.IsIdeal (5 / 3)) {s : Space → ℝ} {B L₀ L₁ : ℝ}
    (h₀ : 0 < L₀) (h₁ : 0 < L₁) (hP : (convectionLayer g s B L₀ L₁).IsEquilibrium) (hB : B ^ 2 ≤ 141 / 40) :
    ∃ X, (convectionLayer g s B L₀ L₁).region.IsAdmissible X ∧
      (convectionLayer g s B L₀ L₁).energy X < (convectionLayer g s B L₀ L₁).energy id := by sorry

/-- **Proposition 10.** The layer of Proposition 8, in equilibrium with an ideal gas, `γ = 5/3`, is an absolute
minimum of the potential energy if `B² ≥ 13/2`, for all horizontal periods. The entropy `s` is any function for which
the layer is an equilibrium. -/
theorem convectionLayer_isMinimum {g : Gas} (hg : g.IsIdeal (5 / 3)) {s : Space → ℝ} {B L₀ L₁ : ℝ} (h₀ : 0 < L₀)
    (h₁ : 0 < L₁) (hP : (convectionLayer g s B L₀ L₁).IsEquilibrium) (hB : 13 / 2 ≤ B ^ 2) :
    (convectionLayer g s B L₀ L₁).IsMinimum := by sorry

section
variable {P : Plasma}

/-- **Theorem 11**, the identity (34), for an ideal gas with `γ > 1` in equilibrium in a bounded region of `ℝ³` with
uniform gravity or none, and for every admissible map `X`. Here `ξ = X - a`, `J = det ∇X`, and `(1/J) (B₀ · ∇) X` is
the field at `X(a)`. -/
theorem energy_sub_eq_pointwise {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsEquilibrium)
    (hb : Bornology.IsBounded P.region.carrier) (hu : P.UniformGravity) {X : Space → Space}
    (hX : P.region.IsAdmissible X) :
    P.energy X - P.energy id = ∫ a in P.region.carrier,
      (P.pressure a * ((fderiv ℝ X a).det ^ (1 - γ) - 1 + (γ - 1) * ((fderiv ℝ X a).det - 1)) / (γ - 1)
        + (fderiv ℝ X a).det * (P.totalPressure (X a) - P.totalPressure a)
        - inner ℝ (X a - a) (∇ P.totalPressure a)
        + (fderiv ℝ X a).det / 2 * ‖(fderiv ℝ X a).det⁻¹ • fderiv ℝ X a (P.field a) - P.field a‖ ^ 2) := by sorry

/-- **Theorem 11**, the test on pairs of points (35), for an ideal gas with `γ > 1` in equilibrium in a bounded region
of `ℝ³` with uniform gravity or none. -/
theorem isMinimum_of_pointwise {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsEquilibrium)
    (hb : Bornology.IsBounded P.region.carrier) (hu : P.UniformGravity)
    (hH : ∀ a ∈ P.region.carrier, ∀ x ∈ P.region.carrier, P.totalPressure a + P.pressure a *
      ((max 0 (1 + (γ - 1) / γ * (inner ℝ (x - a) (∇ P.totalPressure a) / P.pressure a))) ^ (γ / (γ - 1)) - 1)
        ≤ P.totalPressure x) : P.IsMinimum := by sorry

/-- **Theorem 11** for an incompressible fluid of uniform density, whose forces balance, in a bounded region of `ℝ³`
with uniform gravity or none, if the total pressure lies above its tangent planes at all pairs of points. -/
theorem isIncompressibleMinimum_of_pointwise (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.carrier)
    (hu : P.UniformGravity) {ρ : ℝ} (hρ : ∀ a ∈ P.region.carrier, P.density a = ρ)
    (hH : ∀ a ∈ P.region.carrier, ∀ x ∈ P.region.carrier,
      P.totalPressure a + inner ℝ (x - a) (∇ P.totalPressure a) ≤ P.totalPressure x) :
    P.IsIncompressibleMinimum := by sorry

/-- **Theorem 11**, last sentence: the same conclusion for this fluid if the region is convex and the total pressure
is a convex function on it. -/
theorem isIncompressibleMinimum_of_convexOn (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.carrier)
    (hu : P.UniformGravity) {ρ : ℝ} (hρ : ∀ a ∈ P.region.carrier, P.density a = ρ)
    (hc : ConvexOn ℝ P.region.carrier P.totalPressure) : P.IsIncompressibleMinimum := by sorry

/-- **Theorem 12**, first part. Let the forces balance in a bounded region of `ℝ³` with a piecewise smooth wall, and
let almost every point lie on a field line that runs from wall to wall. If every such line is a shortest curve for the
length `∫ |B₀| dl` among the curves that can be deformed into it, then `B₀` has the least energy among all fields with
the same connections. That the field is force-free is not a separate hypothesis. -/
theorem isLeastField_of_isShortest (hP : P.IsBalanced) (hper : P.region.periods = ⊥)
    (hb : Bornology.IsBounded P.region.carrier) (hw : HasPiecewiseSmoothWall P.region.carrier)
    (hL : ∀ᵐ a ∂volume.restrict P.region.carrier, ∃ c T, P.IsTiedLine c T ∧ a ∈ c '' Icc 0 T)
    (hS : ∀ c T, P.IsTiedLine c T → P.IsShortest c T) : P.IsLeastField := by sorry

/-- **Theorem 12**, second part. Let a plasma of uniform pressure and without gravity be in equilibrium in a region
with a bounded cell, and let almost every point lie on a field line that runs from wall to wall. If every such line is
a shortest curve as in the first part, the equilibrium is an absolute minimum of the potential energy among all states
that ideal motion can reach. Here the wall need not be piecewise smooth, and the region may be periodic. -/
theorem isMinimum_of_isShortest (hP : P.IsEquilibrium) (hb : Bornology.IsBounded P.region.cell) (hff : P.IsForceFree)
    (hL : ∀ᵐ a ∂volume.restrict P.region.carrier, ∃ c T, P.IsTiedLine c T ∧ a ∈ c '' Icc 0 T)
    (hS : ∀ c T, P.IsTiedLine c T → P.IsShortest c T) : P.IsMinimum := by sorry

end

section
variable {P : Plasma} {R L : ℝ} {Q b : ℝ → ℝ}

/-- **Theorem 13** (a), first part. Let the forces balance in a rope in a cylinder with `R`, `L > 0`, and let its
field be force-free, `(∇ × B₀) × B₀ = 0`. If its twist `|θ(r)| = |L Q(r)|` does not increase with `r` and
`|θ(0)| ≤ π`, the field has the least energy among all fields with the same connections. -/
theorem rope_isLeastField_of_curl (hR : 0 < R) (hL : 0 < L) (hP : P.IsBalanced)
    (hB : ∀ a ∈ P.region.carrier, cross (curl P.field a) (P.field a) = 0) (hr : P.IsRope R L Q b)
    (hmono : AntitoneOn (fun r => |Q r|) (Icc 0 R)) (h0 : |L * Q 0| ≤ Real.pi) : P.IsLeastField := by sorry

/-- **Theorem 13** (a), second part. Let a rope be in equilibrium in a gas of uniform pressure and without gravity. If
its twist `|θ(r)| = |L Q(r)|` does not increase with `r` and `|θ(0)| ≤ π`, no ideal motion of any size can release
energy. -/
theorem rope_isMinimum (hR : 0 < R) (hL : 0 < L) (hP : P.IsEquilibrium) (hff : P.IsForceFree) (hr : P.IsRope R L Q b)
    (hmono : AntitoneOn (fun r => |Q r|) (Icc 0 R)) (h0 : |L * Q 0| ≤ Real.pi) : P.IsMinimum := by sorry

/-- **Theorem 13** (b). The field of Gold and Hoyle in a cylinder, for `R`, `L`, `B_c > 0`, has the least energy among
all fields with the same connections if and only if its twist `θ = q L` is at most half a turn, `|θ| ≤ π`. -/
theorem goldHoyle_isLeastField {Bc q : ℝ} (hR : 0 < R) (hL : 0 < L) (hB : 0 < Bc)
    (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) : P.IsLeastField ↔ |q * L| ≤ Real.pi := by sorry

end

section
variable {P : Plasma} {R L Bc q : ℝ}

/-- **Proposition 15.** Let the field of Gold and Hoyle with `B_c > 0` fill a rigid cylinder of radius `R > 0` and
length `L > 0`, and let the forces balance. Let `ε = |q| R`, `K = (1 + ε²)^(1/2)` and `θ = q L`. If
`2 π ε + 2 ε² K³ (K |θ| + 2 ε) ≤ 1`, equation (44), no ideal motion of any size can release magnetic energy. -/
theorem thinRope_magneticEnergy_le (hR : 0 < R) (hL : 0 < L) (hB : 0 < Bc) (hP : P.IsBalanced)
    (hr : P.IsRope R L (fun _ => q) (goldHoyle Bc q)) {ε K : ℝ} (hε : ε = |q| * R) (hK : K = √(1 + ε ^ 2))
    (hthin : 2 * Real.pi * ε + 2 * ε ^ 2 * K ^ 3 * (K * |q * L| + 2 * ε) ≤ 1) {X : Space → Space}
    (hX : P.region.IsAdmissible X) : P.magneticEnergy id ≤ P.magneticEnergy X := by sorry

end

section
variable {P : Plasma}

/-- **Theorem 16.** Let the forces balance in an incompressible fluid of density `1` in a bounded region of `ℝ³` with
uniform gravity or none. Let almost every point lie on a field line that runs between held walls in a time `T` with
`T √μ ≤ π`, where `μ ≥ 0` is a number for which (45) holds. Then the equilibrium is an absolute minimum. -/
theorem isIncompressibleMinimum_of_travelTime (hP : P.IsBalanced) (hb : Bornology.IsBounded P.region.carrier)
    (hu : P.UniformGravity) (hρ : ∀ a ∈ P.region.carrier, P.density a = 1) {μ : ℝ} (hμ : 0 ≤ μ)
    (hsemi : ∀ a ∈ P.region.carrier, ∀ x ∈ P.region.carrier,
      P.totalPressure a + inner ℝ (x - a) (∇ P.totalPressure a) - μ / 2 * ‖x - a‖ ^ 2 ≤ P.totalPressure x)
    (hτ : ∀ᵐ a ∂volume.restrict P.region.carrier,
      ∃ c T, P.IsLine c T ∧ c 0 ∈ P.region.held ∧ a ∈ c '' Icc 0 T ∧ T * √μ ≤ Real.pi) :
    P.IsIncompressibleMinimum := by sorry

/-- **Corollary 17.** As in Theorem 16, but with one bound `τ` for the times `T` of almost every line and `τ √μ < π`.
For an ideal gas with `γ > 1`, density `1`, the same field, and the pressure `p₀ + p₁` with a uniform `p₁`, the
equilibrium is an absolute minimum among all admissible maps if `p₁` is large enough. The entropy `s` is any function
for which the new state is an equilibrium. -/
theorem isMinimum_of_travelTime {γ : ℝ} (hγ : 1 < γ) (hg : P.gas.IsIdeal γ) (hP : P.IsBalanced)
    (hb : Bornology.IsBounded P.region.carrier) (hu : P.UniformGravity)
    (hρ : ∀ a ∈ P.region.carrier, P.density a = 1) {μ τ : ℝ} (hμ : 0 ≤ μ)
    (hsemi : ∀ a ∈ P.region.carrier, ∀ x ∈ P.region.carrier,
      P.totalPressure a + inner ℝ (x - a) (∇ P.totalPressure a) - μ / 2 * ‖x - a‖ ^ 2 ≤ P.totalPressure x)
    (hτ : ∀ᵐ a ∂volume.restrict P.region.carrier,
      ∃ c T, P.IsLine c T ∧ c 0 ∈ P.region.held ∧ a ∈ c '' Icc 0 T ∧ T ≤ τ) (hτμ : τ * √μ < Real.pi) :
    ∃ p₂ : ℝ, ∀ p₁ ≥ p₂, ∀ s : Space → ℝ,
      ({ P with pressure := fun a => P.pressure a + p₁, entropy := s } : Plasma).IsEquilibrium →
      ({ P with pressure := fun a => P.pressure a + p₁, entropy := s } : Plasma).IsMinimum := by sorry

end

/-- **Proposition 18**, the field: it is force-free, `∇ × B₀ = √2 B₀`, and vanishes nowhere. -/
theorem curl_testField (a : Space) : curl testField a = √2 • testField a ∧ testField a ≠ 0 := by sorry

/-- **Proposition 18**, first part. For a plasma in equilibrium with this field in the box, with uniform pressure and
without gravity, there are a field line and an admitted curve with negative energy. -/
theorem testBox_not_lineStable {P : Plasma} (hP : P.IsEquilibrium) (h : P.IsTestBox) :
    ∃ c T, P.IsLine c T ∧ ∃ x J, P.IsCompetitor c T x J ∧ P.lineEnergy c T x J < 0 := by sorry

/-- **Proposition 18**, second part. Every such equilibrium is nevertheless an absolute minimum of the potential
energy among all states that ideal motion can reach. -/
theorem testBox_isMinimum {P : Plasma} (hP : P.IsEquilibrium) (h : P.IsTestBox) : P.IsMinimum := by sorry

end PlasmaEnergy
