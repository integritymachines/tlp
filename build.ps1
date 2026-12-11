$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
$log = Join-Path $PSScriptRoot 'build.log'
Set-Content -Path $log -Value 'TLP baseline build'
function Run-Lake {
    param([string[]]$Arguments)
    Add-Content -Path $log -Value ("`n> lake " + ($Arguments -join ' '))
    & lake @Arguments 2>&1 | Tee-Object -FilePath $log -Append
    if ($LASTEXITCODE -ne 0) { throw "lake failed; see build.log" }
}
& lean --version 2>&1 | Tee-Object -FilePath $log -Append
if ($LASTEXITCODE -ne 0) { throw 'Lean/elan setup failed' }
Run-Lake -Arguments @('update')
Run-Lake -Arguments @('exe','cache','get')
Run-Lake -Arguments @('build')
Run-Lake -Arguments @('env','lean','Audit.lean')
