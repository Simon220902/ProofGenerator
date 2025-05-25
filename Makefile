# Default target
all: build

build:
	dotnet build src

run:
	dotnet run --project src

test:
	dotnet test

clean:
	dotnet clean