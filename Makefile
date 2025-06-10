# Default target
all: build

build:
	dotnet build -v m src

run :
	dotnet run --project src

runRunStatistics:
	dotnet run --project src -- "RunStatistics"

runBoxProverTests:
	dotnet run --project src -- "RunBoxProverTests"

test:
	dotnet test

clean:
	dotnet clean
