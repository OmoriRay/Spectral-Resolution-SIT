import Lake
open Lake DSL

package «spectral-sit» where
  version := v!"0.1.0"

-- Restricted Windows hosts can run Lean but cannot create Lake's capture pipes.
-- Use Lake's import order and compiler, inheriting the terminal on this platform.
library_facet direct lib : Unit := do
  let mods ← (← lib.modules.fetch).await
  let lean ← getLean
  let path ← getLeanPath
  for mod in mods do
    createParentDirs mod.oleanFile
    let child ← IO.Process.spawn {
      cmd := lean.toString
      args := #["-DwarningAsError=true", mod.leanFile.toString,
        "-o", mod.oleanFile.toString, "-i", mod.ileanFile.toString]
      env := #[("LEAN_PATH", path.toString)]
      cwd := lib.pkg.dir
    }
    let code ← child.wait
    unless code == 0 do error s!"{mod.name} failed with exit code {code}"
  return Job.nil

@[default_target]
lean_lib SpectralSIT where
  globs := #[.one `SpectralSIT, .submodules `SpectralSIT]
  leanOptions := #[⟨`warningAsError, true⟩]
  defaultFacets := if System.Platform.isWindows then #[LeanLib.facetKind ++ `direct] else #[LeanLib.leanArtsFacet]
